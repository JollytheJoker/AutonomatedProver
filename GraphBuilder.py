from __future__ import annotations

import warnings
from collections import deque
from dataclasses import dataclass
from typing import Union, Tuple, List

from ExpressionTree import Node, Edge, ArgumentSlot
from MObject import Object


@dataclass
class _EdgeBuilder:
    to_node: _NodeBuilder
    weight: Union[int, float, _NodeBuilder]
    parent_node: _NodeBuilder

    def __hash__(self) -> int:
        return hash((
            id(self.to_node),
            id(self.weight),
            id(self.parent_node),
        ))


@dataclass
class _ArgumentSlotBuilder:
    parent_node: _NodeBuilder
    desired_output: Object
    edge_sequence: List[_EdgeBuilder, ...]

    def __hash__(self) -> int:
        return hash((
            id(self.parent_node),
            id(self.desired_output),
        ))


@dataclass
class _NodeBuilder:
    math_object: Object
    argument_slots: Tuple[_ArgumentSlotBuilder, ...]

    def __hash__(self) -> int:
        return hash((
            id(self.math_object),
            id(self.argument_slots),
        ))


class GraphBuilder:

    def __init__(self):
        self._nodes: List[_NodeBuilder] = []
        self._edges: List[_EdgeBuilder] = []
        self._root_node: Union[_NodeBuilder, None] = None

    def add_node(
        self,
        math_object: Object,
        number_of_arguments: int,
        *desired_output: Object,
    ) -> _NodeBuilder:
        """
        Returns and adds a private node builder object.
        """
        if len(desired_output) != number_of_arguments:
            raise ValueError(
                "Number of desired output arguments must be equal to number of arguments"
            )

        node = _NodeBuilder(math_object, ())
        node.argument_slots = tuple(
            _ArgumentSlotBuilder(node, desired_output[i], [])
            for i in range(number_of_arguments)
        )

        self._nodes.append(node)
        return node

    def add_slot_to_node(self, node: _NodeBuilder, desired_output):
        node.argument_slots = (_ArgumentSlotBuilder(node, desired_output, []), )

    @staticmethod
    def add_edge_to_slot(
        node: _NodeBuilder,
        edge: _EdgeBuilder,
        idx: int,
        sequence_index: int = -1
    ):
        """
        Adds an edge to a node argument slot at a desired index.
        """
        if idx >= len(node.argument_slots):
            raise ValueError("Index out of range")

        if sequence_index == -1:
            node.argument_slots[idx].edge_sequence.append(edge)
            return

        if sequence_index >= len(node.argument_slots[idx].edge_sequence):
            raise ValueError("Sequence index is out of range")

        node.argument_slots[idx].edge_sequence.insert(sequence_index, edge)

    def add_edge(
        self,
        to_node: _NodeBuilder,
        weight: Union[int, float, _NodeBuilder],
        from_node: _NodeBuilder,
    ) -> _EdgeBuilder:
        """
        Returns and adds a private edge builder object.
        """
        edge = _EdgeBuilder(to_node, weight, from_node)
        self._edges.append(edge)
        return edge

    @staticmethod
    def change_edge_weight(
        edge: _EdgeBuilder,
        new_weight: Union[int, float, _NodeBuilder],
    ) -> None:
        """
        Changes the weight of an edge.
        """
        edge.weight = new_weight

    def set_root_node(self, root_node: _NodeBuilder):
        """
        Sets the graph's root node.
        """
        self._root_node = root_node

    def build(self) -> Node:
        """
        Builds the graph independently of node creation order.

        Mutable builder nodes are directly transformed into immutable nodes.
        Returns only the graph's root node.
        """
        final_nodes = {
            node: object.__new__(Node)
            for node in self._nodes
        }

        final_edges = {
            edge: object.__new__(Edge)
            for edge in self._edges
        }

        # Convert builder nodes to immutable node objects.
        for builder_node, node in final_nodes.items():
            object.__setattr__(
                node,
                "math_object",
                builder_node.math_object,
            )

            object.__setattr__(
                node,
                "argument_slots",
                tuple(
                    object.__new__(ArgumentSlot)
                    for _ in builder_node.argument_slots
                ),
            )

        # Convert builder edges to immutable edges.
        for builder_edge, edge in final_edges.items():
            object.__setattr__(
                edge,
                "to_node",
                final_nodes[builder_edge.to_node],
            )

            object.__setattr__(
                edge,
                "weight",
                final_nodes[builder_edge.weight] if isinstance(builder_edge.weight, _NodeBuilder) else builder_edge.weight,
            )

            object.__setattr__(
                edge,
                "parent_node",
                final_nodes[builder_edge.parent_node],
            )

        # Edit created argument slots to account for edges.
        for builder_node, node in final_nodes.items():
            for builder_slot, slot in zip(
                builder_node.argument_slots,
                node.argument_slots,
            ):
                object.__setattr__(
                    slot,
                    "parent_node",
                    node,
                )

                object.__setattr__(
                    slot,
                    "desired_output",
                    builder_slot.desired_output,
                )

                object.__setattr__(
                    slot,
                    "edge_sequence",
                    tuple(
                        final_edges[builder_edge]
                        for builder_edge in builder_slot.edge_sequence
                    ),
                )

        if not self._root_node:
            # Remove all nodes that get pointed to
            nodes = self._nodes
            for node in self._nodes:

                for arg_slot in node.argument_slots:
                    for edge in arg_slot.edge_sequence:
                        try:
                            nodes.remove(edge.to_node)
                        except ValueError:
                            continue

            if len(nodes) != 1:
                raise ValueError("Root node not set")
            warnings.warn(f"Root node not set, used: {self._root_node} automatically")
            self._root_node = nodes[0]

        return final_nodes[self._root_node]

    def get_root_node(self) -> _NodeBuilder:
        return self._root_node

def get_builder(root: Node) -> GraphBuilder:
    """ Returns a graph builder object from a given node. """
    builder = GraphBuilder()

    # Discover all nodes
    nodes: list[Node] = []
    visited: set[int] = set()
    queue = deque([root])

    while queue:
        node = queue.popleft()

        if id(node) in visited:
            continue

        visited.add(id(node))
        nodes.append(node)

        for arg_slot in node.argument_slots:
            for edge in arg_slot.edge_sequence:
                queue.append(edge.to_node)

                if isinstance(edge.weight, Node):
                    queue.append(edge.weight)

    # Create all builder nodes
    node_map: dict[int, _NodeBuilder] = {}

    for node in nodes:
        node_map[id(node)] = builder.add_node(node.math_object, len(node.argument_slots), *(argument_slot.desired_output for argument_slot in node.argument_slots))

    # Recreate edges
    for node in nodes:
        builder_node = node_map[id(node)]

        for slot_idx, arg_slot in enumerate(node.argument_slots):
            for edge in arg_slot.edge_sequence:
                new_to_node = node_map[id(edge.to_node)]

                if isinstance(edge.weight, Node):
                    new_weight = node_map[id(edge.weight)]
                else:
                    new_weight = edge.weight

                new_edge = builder.add_edge(to_node=new_to_node, weight=new_weight, from_node=builder_node)
                builder.add_edge_to_slot(builder_node, new_edge, slot_idx)

    builder.set_root_node(node_map[id(root)])
    return builder