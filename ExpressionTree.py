from __future__ import annotations
import uuid
import copy
import math
from collections import deque
from functools import cached_property
from dataclasses import dataclass, field, replace
from MObject import Object, Set, Function, Quantor
from typing import Tuple, Dict, List, Generator, Union, NamedTuple, Callable
from Definitions import definitions, operations


@dataclass
class CycleContext:
    results: Dict[int, Tuple[bool, Union[int, float, Node]]] = field(default_factory=dict) # Fully calculated results
    active_edges: Dict[int, int] = field(default_factory=dict) # Currently calculated edges


@dataclass(frozen=True)
class Edge:
    """
    One directed edge in expression graph
    """
    to_node: Node
    weight: Union[int, float, Node]
    parent_node: Node

    def __eq__(self, other: Edge):
        """ Compare weights. Only compare memory values of to_node and parent_node to avoid reccursion errors on cyclical graphs """
        return _equal_values(self.weight, other.weight) and self.to_node is other.to_node and self.parent_node is other.parent_node

    def __post_init__(self):
        """
        Checks validity of edge by checking if weight is int, infinite, or the node's object's binding status is a natural number.
        If an edge's weight is not 1, it must be a cyclical definition in the graph as it will not be addressed multiple times
        """
        if self.weight != 1:
            if not self.cyclical:
                raise Exception(f"Edge is acycical but got assigned a non-1 valued weight: {self.weight}")
        if isinstance(self.weight, int):
            pass
        elif isinstance(self.weight, float):
            if self.weight != float("inf"):
                raise Exception("Edge weight must be infinite but got finite float value {self.weight}")
        elif isinstance(self.weight, Node):
            node_object = self.weight.node_object
            if len(node_object.binding_quantity) != 1:
                raise Exception(f"Edge weight {self.weight} is not integer valued")

            if isinstance(node_object, Set) and node_object.nested_depth == 0:
                arg_binding = node_object.binding_quantity
                if len(arg_binding) == 1:
                    arg_binding = arg_binding[0]
            else:
                arg_binding = node_object
            if arg_binding == definitions['integers']:
                raise Exception(f"Edge weight {self.weight} is not integer valued")
        else:
            raise Exception(f"Edge weight is {self.weight} but must be integer, initity or integer expression")

    # Cyclical check
    @cached_property
    def _cyclical_information(self) -> Tuple[bool, int]:
        """
        Checks if an edge is cyclical, reccursively.
        An edge is cyclical if at some point it to_node's nodes are the same as the one from the argument slot
        The cylce length is the exact number of applications done to return to the original node
        """
        visited = set()
        parent_id = id(self.parent_node)
        nodes_queue = deque([(self.to_node, 1)])

        if id(self.to_node) == parent_id:
            return True, 1

        while nodes_queue:
            node, cycle_length = nodes_queue.popleft()
            for argument_slot in node.argument_slots:
                sub_cycle_length = 1
                for i, edge in enumerate(argument_slot.edge_sequence):
                    child_node = edge.to_node
                    id_val = id(child_node)
                    new_cycle_length = _add_values(cycle_length, sub_cycle_length)

                    if id_val == parent_id:
                        return True, new_cycle_length
                    if id_val in visited:
                        continue

                    visited.add(id_val)
                    nodes_queue.append((child_node, new_cycle_length))

                    # Only iterate to the next to last edge, as the last edge is either acyclical or is in the currently discovered cycle (preventing reccursion errors)
                    # Last edge (weight is not important to sub_cycle_length)
                    if i == len(argument_slot.edge_sequence) - 1:
                        sub_cycle_length = _add_values(sub_cycle_length, 1)
                        continue

                    # Add the cycle length of the edge to the sub_cycle_length to increase cylce_length of next edges to account for
                    sub_cycle_length = _add_values(sub_cycle_length, _mul_values(edge.cycle_length, edge.weight))
        return False, 0

    @cached_property
    def cyclical(self) -> bool:
        return self._cyclical_information[0]

    @cached_property
    def cycle_length(self) -> int:
        """ Is the edge's cycle length not regarding its own weight, thus the amount of steps to traverse the cycle once """
        return self._cyclical_information[1]

    def get_cycle(self) -> List[Node]:
        """ Wrapper function for private _get_cycle_nodes function """
        if not self.cyclical:
            return []
        return _get_cycle_nodes(self.parent_node, self.cycle_length)

@dataclass(frozen=True, eq=False)
class ArgumentSlot:
    """
    Sequence of edges
    """
    parent_node: Node
    desired_output: Object
    desired_output_type: type[Object] = Set
    edge_sequence: Tuple[Edge, ...] = field(default_factory=tuple)

    @cached_property
    def output_object(self) -> Object:
        """ The output of the last (or in sequence first) edge as an object """
        obj = self.edge_sequence[0].to_node.node_object
        if isinstance(obj, Set):
            return replace(obj, nested_depth=self.nested_depth)
        return obj

    @cached_property
    def number_of_applications(self) -> Union[int, float, Node]:
        """ Returns the sum of all edges' cycle lengths """
        res = self.edge_sequence[0].cycle_length
        for edge in self.edge_sequence:
            res = _add_values(res, edge.cycle_length)
        return res

    @cached_property
    def nested_depth(self) -> int:
        """ Returns the itteratively calculated nested depth of the argument chain """
        child_node = self.edge_sequence[-1].to_node.node_object
        if not isinstance(child_node, Set):
            return 1

        return child_node.nested_depth

        '''for edge in self.edge_sequence[::-1][:-1]:
            difference = nested_depth - edge.to_node.node_object.nested_depth
            if difference < 0:
                raise Exception(f"Nested depth doesn't suffice for functions input {edge.to_node.math_object}")

            nested_depth = edge.to_node.math_object.binding_quantity[1].nested_depth + difference
        return nested_depth'''

    @property
    def quantor(self) -> Quantor:
        """ Checks if any edges math_objects' quantor is not FORALL """
        return Quantor.EXISTS if any(edge.to_node.math_object.quantor == Quantor.EXISTS or edge.to_node.math_object.quantor == Quantor.DEFINE for edge in self.edge_sequence) else Quantor.FORALL

    @classmethod
    def create(cls, parent_node: Node, desired_output: Object, edge_sequence: Union[List[Edge], Tuple[Edge, ...]] = tuple()) -> ArgumentSlot:
        """ Creates a new argument slot. Simplifies edge_sequence """
        return cls(parent_node, desired_output, cls._simplify(edge_sequence, parent_node))

    def compare(self, other: ArgumentSlot, comparison_function: Callable) -> bool:
        """ General comparison function for given comparator (such as '==' or 'id_less_eq') """
        # Direct filtering
        if self is other:
            return True
        if not self.edge_sequence and not other.edge_sequence:
            return True
        if (self.edge_sequence and not other.edge_sequence) or (not self.edge_sequence and other.edge_sequence):
            return False

        # Cylic modulo reduction
        state_self = CycleState(edge_sequence=list(self.edge_sequence))
        state_other = CycleState(edge_sequence=list(other.edge_sequence))

        return _boolean_cmr(state_self, state_other, comparison_function)

    def __eq__(self, other: ArgumentSlot):
        """ Strict equality check of every edge in argument sequence """
        return self.compare(other, eq)

    def id_less_eq(self, other: ArgumentSlot):
        """ Strict equality check of every edge in argument sequence but without regarding objects id """
        return self.compare(other, id_less_eq)

    def __post_init__(self):
        """ Checks if edges are valid and if all edge sequence node-objects' output is desired object """
        cyclical_flag = True
        number_of_edges = len(self.edge_sequence)
        for i, edge in enumerate(self.edge_sequence):
            # If pointed node is not a function graph would terminate. This contradicts the existence of next values in the slot
            if i < number_of_edges - 1:
                if not isinstance(edge.to_node.math_object, Function):
                    raise Exception(f"Since argument slot {self} has more edges after {edge}, this edge can't be a non-function")

            # If the last edge wasn't cyclical, we can't have new edges going out from this node as it is never reached again
            if not cyclical_flag:
                raise Exception(f"Last edge was acyclical, but given is additional edge {edge}")
            if not edge.cyclical:
                cyclical_flag = False

            # Edge valid as slot argument
            to_node_object = edge.to_node.node_object
            if isinstance(to_node_object, Function):
                to_node_object = to_node_object.binding_quantity[1]

            if isinstance(to_node_object, Set):
                if not to_node_object.binding_quantity:
                    edge_binding = (to_node_object, )
                else:
                    edge_binding = to_node_object.binding_quantity
            else:
                raise Exception(f"Interal error {to_node_object} is of type Set")

            if not self.desired_output.binding_quantity:
                desired_binding = (self.desired_output, )
            else:
                desired_binding = self.desired_output.binding_quantity

            for e_binding, d_binding in zip(edge_binding, desired_binding):
                if not e_binding.subset_of(d_binding):
                    raise Exception(f"Edge's binding_quantity doesn't match the desired output {edge_binding} vs. {desired_binding}")

    def get_pointed_nodes(self) -> Tuple[Node, ...]:
        return tuple(edge.to_node for edge in self.edge_sequence)

    @cached_property
    def get_pointed_ids(self) -> Tuple[int, ...]:
        return tuple(id(edge.to_node) for edge in self.edge_sequence)

    @staticmethod
    def _simplify(edge_sequence: Union[List[Edge], Tuple[Edge, ...]], parent_node: Node) -> Tuple[Edge, ...]:
        """ Combines edges that point to the same node to formalize and canonize """
        new_edge_sequence = []
        i = -1
        while (i := i + 1) < len(edge_sequence):
            new_node = edge_sequence[i].to_node
            new_weight = edge_sequence[i].weight

            while i < len(edge_sequence) and (next_edge := edge_sequence[i + 1]).to_node is new_node:
                new_weight = _add_values(new_weight, next_edge.weight)
                i += 1
            new_edge_sequence.append(Edge(to_node=new_node, weight=new_weight, parent_node=parent_node))

        return tuple(new_edge_sequence)

    def to_string(self, visited: set[Node]):
        res = '《'
        for edge in self.edge_sequence[:-1]:
            res += f'[{edge.weight}]{edge.to_node.math_object}, '
        return res[:-2] + '》' + self.edge_sequence[-1].to_node.to_string(visited)

class CycleState(NamedTuple):
    """ Capsule one state of a graph for one cycle on CMR-algorithm """
    edge_sequence: List[Edge]
    full_cycle_length: int | None = None
    idx: int = 0
    shift: int = 0


@dataclass(frozen=True, eq=False)
class Node:
    """
    One node in the expression graph. Contains its argument slots
    """
    math_object: Object
    argument_slots: Tuple[ArgumentSlot, ...] = field(default_factory=tuple)

    @cached_property
    def node_object(self) -> Object:
        """ Recursively build up the node tuple using the function at the node """
        if not self.argument_slots:
            return self.math_object

        # Test if any child_node is of type function
        if any(isinstance(arg_slot.edge_sequence[-1].to_node.node_object, Function) and desired_type is not Function for arg_slot, desired_type in zip(self.argument_slots, self.math_object.desired_input_types)):
            functional_replacement: List = [None] * len(self.argument_slots)
            for i, arg_slot in enumerate(self.argument_slots):
                if isinstance(arg_slot.edge_sequence[-1].to_node.node_object, Function):
                    functional_replacement[i] = arg_slot.edge_sequence[-1].to_node.node_object.binding_quantity[0]

            # Replace inputs that are function with according input
            node_object_binding_tuple = Set(tuple(new_entry if new_entry else self.math_object.binding_quantity[0].binding_quantity[i] for i, new_entry in enumerate(functional_replacement)), nested_depth=1)

            return replace(self.math_object, binding_quantity=(node_object_binding_tuple, self.math_object.binding_quantity[1]), association='')

        # Combination of quantors in slots
        quantor = Quantor.EXISTS if any(argument_slots.quantor == Quantor.EXISTS or argument_slots.quantor == Quantor.DEFINE for argument_slots in self.argument_slots) else Quantor.FORALL
        standart_output = _get_object_instance_of_functions_standart_output(self.math_object)

        # Get the output type by checking if any input is set instead of variable if variable was given. E.g., f(X) will be a set, but the output of x was normally defined as output variables.
        difference = _get_nested_depth_difference(self, self.math_object.binding_quantity[0])

        # Set obj_id to None, since the output object is not a formally defined object
        if isinstance(standart_output, Set):
            res = replace(standart_output, nested_depth=standart_output.nested_depth + difference, quantor=quantor)
            res.__dict__["obj_id"] = None
            return res
        res = replace(standart_output, quantor=quantor)
        res.__dict__["obj_id"] = None
        return res

    def __post_init__(self):
        """ If node has argument slots checks if math_object is of type function """
        if not isinstance(self.math_object, Object):
            raise Exception(f"{self.math_object} must be of instance Object")

        if self.argument_slots:
            if not isinstance(self.math_object, Function):
                raise Exception(f"Since argument slots exist this node must be a function, but isn't {type(self.math_object)}")
            if len(self.argument_slots) != max(len(self.math_object.binding_quantity[0].binding_quantity), 1):
                raise Exception(f"Number of argument slots {len(self.argument_slots)} doesn't match number of binding_quantity input sets {len(self.math_object.binding_quantity[0].binding_quantity)}")

    @cached_property
    def taged_objects(self) -> List[Object]:
        """ Returns all the tree's taged objects. Tags are indicted by a # infront of the name, the index is the following number """
        taged_objects = []
        for node in self.get_all_nodes():
            if node.math_object.association[0] == '#':
                taged_objects.append(node.math_object)
        return taged_objects

    def __call__(self, *args) -> Node:
        """ Replaces every taged object with according indexed argument """
        # Check validity
        idx_object_dict = {}
        for obj in self.taged_objects:
            idx = int(obj.association[1:])
            if idx not in idx_object_dict.keys():
                idx_object_dict[idx] = obj
            else:
                # Collision check
                if obj is not idx_object_dict[idx]:
                    raise Exception(f"There is a collision between {obj} and {idx_object_dict[idx]}")

        if not idx_object_dict:
            raise Exception(f"There are no tagged objects in {self}")

        if len(idx_object_dict.keys()) != max(idx_object_dict.keys()) + 1:
            raise Exception(f"{self} does not use all argument slots")
        if len(idx_object_dict.keys()) != len(args):
            raise Exception(
                f"{self} requieres {len(idx_object_dict.keys())} arguments to be called, but was given {len(args)}")

        # Create the according replacement list
        remap_dict = {obj : arg for (_, obj), arg in zip(sorted(idx_object_dict.items(), key=lambda x: x[0]), args)}
        return self.remap_objects(remap_dict)

    def insert_argument(self, *args) -> Node:
        """
        Makes node creation easier for user.
        When calling on a node with arguments, given objects are automatically input into argument slots.
        """
        # Call is valid?
        if not isinstance(self.node_object, Function):
            raise Exception(f"{self} is not a functoin that can intake arguments")
        if not isinstance(self.math_object, Function):
            raise TypeError("Node's math_object must be of type function to be called")
        if len(args) != max(len(self.math_object.binding_quantity[0].binding_quantity), 1):
            raise Exception(f"{self.math_object} must be given exacltly {max(len(self.math_object.binding_quantity[0].binding_quantity), 1)} arguments")
        if self.argument_slots:
            # Here the function has an argument slot filled in. Thereby try to insert the argument at the end of argument_slots' nodes
            idx = 0
            new_argument_slots = []
            for arg_slot in self.argument_slots:
                end_edge = arg_slot.edge_sequence[-1]

                if isinstance(end_edge.to_node.node_object, Function):
                    # Insert argument
                    # TODO: Maybe one must insert multiple arguments
                    new_end_node = end_edge.to_node.insert_argument(args[idx])
                    idx += 1
                    end_edge = replace(end_edge, to_node=new_end_node)

                new_argument_slots.append(replace(arg_slot, edge_sequence=arg_slot.edge_sequence[:-1] + (end_edge, ), desired_output_type=Set))
            return replace(self, argument_slots=tuple(new_argument_slots))

        # Define new argument slots checking for input types and generating nodes/edges accordingly
        new_argument_slots = []
        binding_quantity = self.math_object.binding_quantity[0].binding_quantity if self.math_object.binding_quantity[0].binding_quantity else (self.math_object.binding_quantity[0], )
        for i, (_arg, binding) in enumerate(zip(args, binding_quantity)):
            if isinstance(_arg, Object):
                # If _arg is an object, we add it as a direct new node argument of the function
                if isinstance(_arg, Function):
                    arg = _arg.binding_quantity[1]
                else:
                    arg = _arg

                if isinstance(arg, Set) and arg.nested_depth == 0:
                    arg_binding = arg.binding_quantity
                    if len(arg_binding) == 1:
                        arg_binding = arg_binding[0]
                elif isinstance(arg, Set):
                    # Check if binding is powerSet of arg
                    if len(binding.binding_quantity) == 1 and arg.subset_of(binding.binding_quantity[0]):
                        arg_binding = binding
                    else:
                        arg_binding = arg
                else:
                    arg_binding = arg
                if arg_binding != binding and not arg_binding.subset_of(binding):
                    raise Exception(f"{self.math_object} must be given object of type {binding} at position {i}, but was given {arg.__repr__()}, [{_arg}]")

                if isinstance(_arg, Set):
                    arg_slot = ArgumentSlot(edge_sequence=(Edge(to_node=Node(arg), weight=1, parent_node=self), ), parent_node=self, desired_output=binding, desired_output_type=Set)
                else:
                    arg_slot = ArgumentSlot(edge_sequence=(Edge(to_node=Node(_arg), weight=1, parent_node=self,), ), parent_node=self, desired_output=binding, desired_output_type=type(_arg))
                new_argument_slots.append(arg_slot)

            elif isinstance(_arg, Node):
                arg = _arg

                # If arg is a node, we add it as a direct argument of the function
                if isinstance(arg.node_object, Function):
                    arg_binding = (arg.node_object.binding_quantity[1], )
                elif not arg.math_object.binding_quantity:
                    arg_binding = (arg.node_object, )
                else:
                    arg_binding = arg.node_object.binding_quantity

                if not binding.binding_quantity:
                    binding_quantity = (binding, )
                else:
                    binding_quantity = binding.binding_quantity

                if arg_binding != binding_quantity:
                    raise Exception(f"{self.math_object} must be given object of type {binding} at position {i}")
                arg_slot = ArgumentSlot(edge_sequence=(Edge(to_node=arg, weight=1, parent_node=self), ), parent_node=self, desired_output=binding)
                new_argument_slots.append(arg_slot)

            else:
                # TODO: implement other input types for node creation
                raise NotImplementedError("Other inputs for functions aren't yet implemented")
        return Node(self.math_object, argument_slots=tuple(new_argument_slots))

    def __str__(self) -> str:
        return self.to_string(set())

    def to_string(self, visited: set) -> str:
        if self in visited:
            return '_'

        visited |= {self}

        if not self.argument_slots:
            return str(self.math_object)

        res = f'{self.math_object}('

        for arg_slot in self.argument_slots:
            # Since this is an argument for validity of the argument slot edges have to be cyclical if there is a next edge (except an infinite case)
            if len(arg_slot.edge_sequence) > 1:
                res += '《'
            for edge in arg_slot.edge_sequence:
                if edge.cyclical:
                    cycle = _get_cycle_nodes(edge.parent_node)

                    res += f'[{edge.weight}]|'
                    for cycle_node in cycle[1:]:
                        if '_' in res:
                            res = res.replace('_',f'{cycle_node.math_object}(', 1)
                        else:
                            res += f'{cycle_node.math_object}('

                        for inner_arg_slot in cycle_node.argument_slots:
                            # Avoid reccursion
                            if any(edge.to_node in cycle for edge in inner_arg_slot.edge_sequence):
                                res += '_'
                            else:
                                res += inner_arg_slot.to_string(visited)

                            res += ', '

                        res = res[:-2] + ')'
                    res += '|'

                else:
                    to_node = edge.to_node

                    if to_node is self:
                        res += '..., '
                    else:
                        res += to_node.to_string(set()) + ', '
                if len(arg_slot.edge_sequence) > 1:
                    res += '; '
            if len(arg_slot.edge_sequence) > 1:
                res = res[:-4] + '》  '
        return res[:-2] + ')'

    def __hash__(self) -> int:
        """
        We want
        1. No reccursion errors
        2. If A == B => hash(A) == hash(B)
        The idea is to generate a finite sequence that incoperates the entire graph structure,
        so there would be a bijective mapping between this node as a graph and its here generated sequence.
        We thereby itteratively build a sequence using only inserting interal values, progressing through the graph.
        If we meet an already met node, we simply add its internal values and don't update.
        The use of decorators (e.g. "NODE") will allow to keep structural uniformity.
        We give new nodes an index or local reference id, to prevent collisions, when having the same internal content.
        Note: Since order matters in the graphs, there's no need for canonilization """
        sequence: List[str | Object | int | type] = ["NEW NODE", self.math_object, 0]
        processing_queue = deque([self])
        visited_ids = {id(self): 0}
        node_counter = 1

        while processing_queue:
            node = processing_queue.popleft()
            # Add information of node and it's number in sequence
            sequence.append("NODE")
            sequence.append(visited_ids[id(node)])

            # Traverse graph
            for argument_slot in node.argument_slots:
                # Argument slot signature
                sequence.append("SLOT")
                sequence.append(argument_slot.desired_output)
                sequence.append(argument_slot.desired_output_type)

                for edge in argument_slot.edge_sequence:
                    # Edge signature
                    sequence.append("EDGE")
                    sequence.append(edge.weight)

                    new_node = edge.to_node
                    # Only process if wasn't visited already
                    if id(new_node) not in visited_ids.keys():
                        sequence.append("NEW NODE")
                        processing_queue.append(new_node)
                        # Since we have a new node we must give the information of its internal content
                        sequence.append(new_node.math_object)
                        # Give, according numerical value to node in sequence
                        visited_ids[id(new_node)] = node_counter
                        node_counter += 1
                    sequence.append("NODE")
                    sequence.append(visited_ids[id(new_node)])

        # Having generated a unique sequence incoperating the entire graph strucutre, we can now return the hash value
        return hash(tuple(sequence))

    def compare(self, other: Node, comparison_function: Callable) -> bool:
        """ General comparison function for given comparator (such as == or id_less_eq) """
        if self is other:
            return True

        if self.math_object != other.math_object:
            return False

        if len(self.argument_slots) != len(other.argument_slots):
            return False

        for self_slot, other_slot in zip(self.argument_slots, other.argument_slots):
            if not comparison_function(self_slot, other_slot):
                return False

        return True

    def contains(self, other: Node, comparison_function: Callable) -> bool:
        """ Tries to find if this graph contains an other using a given comparison function """
        for node in self.get_all_nodes():
            # TODO: What is if comparison function is true for specific traversal state (e.g., completed cycle twice (4 -> 2) == 2)
            if node.compare(other, comparison_function):
                return True
        return False

    def __eq__(self, other: Node) -> bool:
        """ Strict equality check in every single attribute """
        if not isinstance(other, Node):
            return False
        return self.compare(other, eq)

    def id_less_eq(self, other: Node) -> bool:
        """ Checks if the other node is exactly the same as self, but without checking for ids """
        return self.compare(other, id_less_eq)

    @cached_property
    def negation(self) -> Node:
        """ Negates the node's quantors """
        # TODO: Implement
        return self

    def primitive_eq(self, other: Node, print_trace: bool = False):
        """ Runs primitive equal check between two nodes. They are equal if type and binding quantity are the same """
        if print_trace: print(f"Checking {self} == {other}")
        if self is other:
            return True

        self_obj = self.node_object
        other_obj = other.node_object
        if type(self_obj) is not type(other_obj):
            if print_trace: print(f"False: Type didn't match: {type(self_obj)} & {type(other_obj)}")
            return False

        # Two applications (thus obj_id = None) can only equal if their functions are equal and child_nodes are primitively equal
        if self_obj.obj_id is other_obj.obj_id is None:
            if self.math_object == other.math_object:
                if len(self.argument_slots) != len(other.argument_slots):
                    return False
                for self_argument_slot, other_argument_slot in zip(self.argument_slots, other.argument_slots):
                    self_argument_slot_output_object = self_argument_slot.output_object
                    other_argument_slot_output_object = other_argument_slot.output_object

                    if type(self_argument_slot_output_object) is not type(other_argument_slot_output_object):
                        if print_trace: print(f"False: Argumentchains output types unequal {type(self_argument_slot_output_object)} & {type(other_argument_slot_output_object)}")
                        return False
                    if self_argument_slot_output_object.binding_quantity != other_argument_slot_output_object.binding_quantity and \
                        _more_general_binding(self_argument_slot_output_object.binding_quantity, other_argument_slot_output_object.binding_quantity) and \
                        _more_general_binding(other_argument_slot_output_object.binding_quantity, self_argument_slot_output_object.binding_quantity):
                        if print_trace: print(f"False: Argumentchains' binding_quantity unequal {self_argument_slot_output_object} & {other_argument_slot_output_object} and not subset of each other")
                        return False
                    if isinstance(self_argument_slot_output_object, Set) and isinstance(other_argument_slot_output_object, Set):
                        if self_argument_slot_output_object.nested_depth != other_argument_slot_output_object.nested_depth:
                            if print_trace: print(f"False: Nested depth of argumentchains is unequal {self_argument_slot_output_object} & {other_argument_slot_output_object}")
                            return False

                if print_trace: print("True: All argument_chains and functions are equal")
                return True
            if print_trace: print(f"False: Different functions, {self.math_object.__repr__()} & {other.math_object.__repr__()}")
            return False

        # Special case: Obj_ids
        if self_obj.obj_id and other_obj.obj_id:
            if (self_obj.binding_quantity == other_obj.binding_quantity or _more_general_binding(self_obj.binding_quantity, other_obj.binding_quantity) or _more_general_binding(other_obj.binding_quantity, self_obj.binding_quantity)) and (self_obj.quantor == Quantor.FORALL or other_obj.quantor == Quantor.FORALL):
                if print_trace: print(f"True: Node object's type and binding status equal. Since both are for all over same domain, the objects are the same {self} == {other}")
                return True
            if self_obj.obj_id != other_obj.obj_id:
                if print_trace: print(f"False: Object ids are not -1 but differ: {self_obj.obj_id} & {other_obj.obj_id}")
                return False

        # Direct primitve comparison
        if self_obj.binding_quantity != other_obj.binding_quantity:
            return False
        if isinstance(self_obj, Set) and isinstance(other_obj, Set):
            if self_obj.nested_depth != other_obj.nested_depth:
                return False

        if print_trace: print(f"True: Node object's type {'and object ids are' if self_obj.obj_id is None or other_obj.obj_id is None else 'is'} equal")
        return True

    def primitive_contains(self, other: Node, visited: set = None, print_trace: bool = False) -> Generator[Tuple[Node, Union[Node, None]]]:
        """
        Runs primitive recursive check on tree structure to yield possible equal nodes as well as parent nodes.
        Reccursively checks for all from root_node reachable nodes if they are primitvely_equal to the other node.
        """
        if print_trace: print(f"Checking {other} contains {self}")
        if not visited:
            visited = set()
        if id(self) in visited:
            return

        visited.add(id(self))
        if self.primitive_eq(other, print_trace):
            if print_trace: print(f"{self} == {other}")
            yield self, None

        # Generate all possible sub_graphs going on from this
        for argument_slot in self.argument_slots:
            for edge in argument_slot.edge_sequence:
                new_node = edge.to_node

                for res, parent in new_node.primitive_contains(other, visited, print_trace):
                    if parent:
                        yield res, parent
                    else:
                        yield res, self

        if print_trace: print("Contains check done")


    def get_mappings_dict_for_replacement(self, other: Node, mapping: Dict[Node, Node] = None, print_trace: bool = False) -> Tuple[Dict[Node, Node], bool]:
        """ Recursively checks what nodes had to be replaced to make self, the other node """
        if not mapping:
            mapping = {}
        self_math_object = self.math_object
        other_math_object = other.math_object

        # LEAVE-NODES
        if not self.argument_slots:
            # Self is a leave-node, hence other must also be leave-node with the same math_object for possible mapping
            if other.argument_slots:
                return mapping, False
            if self_math_object == other_math_object and other_math_object.quantor == Quantor.FORALL:
                mapping[self] = other

        if not other.argument_slots:
            # Other is leave-node. It's math_object must be the same as self's node object
            if self.node_object == other_math_object and other_math_object.quantor == Quantor.FORALL:
                mapping[self] = other

        # SIMPLE EQUALITY CHECKS
        if self_math_object != other_math_object:
            if print_trace: print(f"Can't map {self} - {other} because {self.math_object} != {other.math_object}")
            return mapping, False
        if len(self.argument_slots) != len(other.argument_slots):
            if print_trace: print(
                f"Can't map, because child chains don't match: {len(self.argument_slots)} & {len(other.argument_slots)}")
            return mapping, False

        # CMR TO EQUAL OR LEAVE-NODE CASE
        for self_argument_slot, other_argument_slot in zip(self.argument_slots, other.argument_slots):
            state_self = CycleState(edge_sequence=list(self_argument_slot.edge_sequence))
            state_other = CycleState(edge_sequence=list(other_argument_slot.edge_sequence))

            self_reduced, other_reduced, valid_cmr = cmr(state_self, state_other, eq)
            # If CMR under strict equality is false, we would need to map the exit point's nodes to each other
            if not valid_cmr:
                # CMR can fataly fail such that not even mapping works for comparison, e.g., when cycles have different phase shifts that might require differend node-mappings
                if not self_reduced or not other_reduced:
                    return mapping, False
                mapping[self_reduced] = other_reduced

        return mapping, True

    def get_sub_graph_mappings(self, other: Node) -> List[Dict[Node, Node]]:
        """ Gets all the possible mapping dictionaries from get_mappings_dict_for_replacement of all the subgraphs """
        mappings = []
        for node in self.get_all_nodes():
            mapping, valid = node.get_mappings_dict_for_replacement(other)
            if valid and mapping:
                mappings.append(mapping)
        return mappings

    def remap_objects(self, mapping: Dict[Node, Node], memo: Dict[Node, Node] = None) -> Node:
        """ Rebuilds ExpressionTree by replacing nodes with mapping nodes. Use memo parameter to stop rebuilding the same nodes multiple times """
        if memo is None:
            memo = {}

        if self in memo:
            return memo[self]
        if self in mapping:
            return mapping[self]

        # Temporary memo entry
        memo[self] = self

        new_argument_slots = []
        for argument_slot in self.argument_slots:
            new_edge_sequence = []
            for edge in argument_slot.edge_sequence:
                new_node = edge.to_node.remap_objects(mapping, memo)
                new_edge_sequence.append(Edge(new_node, edge.weight, argument_slot.parent_node))
            new_argument_slots.append(replace(argument_slot, edge_sequence=tuple(new_edge_sequence)))

        new_node = Node(math_object=self.math_object, argument_slots=tuple(new_argument_slots))

        memo[self] = new_node
        return new_node

    def _remap_math_objects(self, mapping: Dict[Object, Object]) -> Node:
        """ Rebuilds this expressionTree by replacing nodes' math_objects with other math_objects. """
        copy_self = copy.deepcopy(self)
        for node in copy_self.get_all_nodes():
            if node.math_object in mapping:
                node.__dict__['math_object'] = mapping[node.math_object]

            # Also replace edge weigth
            for arg_slot in node.argument_slots:
                for edge in arg_slot.edge_sequence:
                    if not isinstance(edge.weight, Node):
                        continue
                    edge.__dict__['weight'] = edge.weight._remap_math_objects(mapping)

        return copy_self

    @cached_property
    def kbo_weight(self) -> int:
        """ Returns the KBO weight for this node the weight will be calculated recursively """
        weight = 1
        for argument_slot in self.argument_slots:
            for edge in argument_slot.edge_sequence:
                if edge.cyclical:
                    if isinstance(edge.cycle_length, int) and isinstance(edge.weight, int):
                        weight += edge.cycle_length * edge.weight
                    else:
                        # TODO: Fix edge weights in that case
                        return int('inf')

        return weight

    def get_all_nodes(self) -> List[Node]:
        """ Returns a list of all nodes that can be reached from this node """
        queue = deque([self])
        visited = []
        while queue:
            node = queue.popleft()

            for argument_slot in node.argument_slots:
                for edge in argument_slot.edge_sequence:
                    new_node = edge.to_node

                    if new_node in visited:
                        continue
                    queue.append(new_node)
            visited.append(node)

        return visited

    def create_shadow(self, object_dict: Union[dict[Union[str, Object], Union[str, Object]], None] = None) -> Tuple[Node, dict[str, str]]:
        """
        Returns a shadow version of the node that removes names from undefined objects and creates shadow objects of them to avoid id-mismatches when they weren't defined properly independent upon creation
        This is specificially done by replacing every for_all object with a copy and different name
        """
        if object_dict is None:
            object_dict = {}

        for node in self.get_all_nodes():
            if node.math_object.quantor == Quantor.FORALL and node.math_object not in object_dict.keys():
                object_dict[node.math_object] = node.math_object.generated_copy()

        return self._remap_math_objects({s : t for s, t in object_dict.items() if isinstance(s, Object) and isinstance(t, Object)}), object_dict

    @cached_property
    def leave_node(self):
        return self.argument_slots == ()

# UNION OF DIFFERENT OBJECT FUNCTIONS
def eq(obj, other):
    if isinstance(obj, Edge) or isinstance(obj, ArgumentSlot) or isinstance(obj, Node) or isinstance(obj, Object):
        return obj == other
    raise Exception(f"Can not compare {obj} and {other}, '=' isn't defined for {type(obj)}")

def id_less_eq(obj, other):
    if isinstance(obj, ArgumentSlot) or isinstance(obj, Node):
        return obj.id_less_eq(other)
    raise Exception(f"Can not compare {obj} and {other}, id_less_eq is not defined for {type(obj)}")

def structrual_eq(obj, other):
    if isinstance(obj, ArgumentSlot) or isinstance(obj, Node):
        return obj.structrual_equal(other)
    raise Exception(f"Can not compare {obj} and {other}, structural_eq is not defined for {type(obj)}")

# HELPER FUNCTIONS FOR NODE OBJECT CREATION
def _get_object_instance_of_functions_standart_output(obj: Object) -> Object:
    """ Returns an instance of an element in the functions standart output """
    if not isinstance(obj, Function):
        raise Exception(f"Can only give instance for function-type arguments")

    image_set = obj.binding_quantity[1]
    if not isinstance(image_set, Set):
        raise Exception(f"Unmappable type {type(image_set)}")

    if image_set.nested_depth == 0:
        raise Exception("Can't map onto one variable")

    if not image_set.binding_quantity:
        return Set(binding_quantity=(image_set, ), nested_depth=image_set.nested_depth - 1)
    return replace(image_set, nested_depth=image_set.nested_depth - 1)

def _get_nested_depth_difference(node: Node, expected: Object) -> int:
    """ Given one expected object calculates by how much expected objects nested_depht must be changed if any node's input slots leaf values is of higher nested_depth """
    depth_difference = 0
    if not isinstance(expected, Set):
        raise Exception(f"Function can't map from non-set. Given type: {type(node)}")

    if expected.nested_depth == 0:
        raise Exception("Can't map from one variable")

    if not expected.binding_quantity:
        expected = Set(binding_quantity=(expected, ), nested_depth=expected.nested_depth, quantor=expected.quantor)

    if len(node.argument_slots) != len(expected.binding_quantity):
        raise Exception(f"Functions argument slots don't match the inputs binding_quantity. Given {len(node.argument_slots)} arguments, but accepts {len(expected.binding_quantity)}")

    for argument_slot, binding_set in zip(node.argument_slots, expected.binding_quantity):
        if argument_slot.nested_depth + 1 < binding_set.nested_depth:
            raise Exception(f"Input is of to low nested_depth {argument_slot.nested_depth} to {binding_set.nested_depth}")
        depth_difference = max(depth_difference, argument_slot.nested_depth - binding_set.nested_depth + 1)

    return depth_difference

def _get_cycle_nodes(start_node: Node, desired_length: int = -1) -> List[Node]:
    """ Returns the list of nodes that lead to the cycle as parents """
    # Use simple BFS TODO: Upgrade to bidirectional BFS for efficiency
    # TODO: Issue what if two different paths of same lenght lead to start_node; need to return multiple paths
    queue = deque([(start_node, 0)])
    parent_nodes: Dict[int, Union[None, Node]] = {id(start_node): None}
    visited = set()

    while queue:
        node, cycle_length = queue.popleft()

        for argument_slot in node.argument_slots:
            sub_cycle_length = 1
            for edge in argument_slot.edge_sequence:
                child_node = edge.to_node

                if child_node is start_node:
                    if not _equal_values(_add_values(cycle_length, sub_cycle_length), desired_length) and desired_length != -1:
                        continue

                    path = []
                    while node:
                        path.append(node)
                        node = parent_nodes[id(node)]
                    return path[::-1]

                id_val = id(child_node)
                if id_val in visited:
                    continue

                new_cycle_length = _add_values(cycle_length, sub_cycle_length)
                visited.add(id_val)
                parent_nodes[id_val] = node
                queue.append((child_node, new_cycle_length))
                # Add the cycle length of the edge to the sub_cycle_length to increase cylce_length of next edges to account for
                sub_cycle_length = _add_values(sub_cycle_length, _mul_values(edge.cycle_length, edge.weight))
    raise Exception("No cycle found")

# SIMPLE OPERATIONS ON NUMBERS AND COMPARISONS
def _equal_values(lhs: Union[int, float, Node], rhs: Union[int, float, Node]) -> bool:
    """ Returns if lhs is equal to rhs by comparing nodes if neseccary"""
    if isinstance(lhs, float): return rhs == float("inf")
    if isinstance(lhs, int) and isinstance(rhs, int): return lhs == rhs
    if not isinstance(lhs, Node): return _equal_values(_to_node(lhs), rhs)
    if not isinstance(rhs, Node): return _equal_values(lhs, _to_node(rhs))
    # TODO: Implement Node comparison on integer valued expressions
    return True

def _is_greater(lhs: Union[int, float, Node], rhs: Union[int, float, Node]) -> bool:
    """ Returns if lhs is greater or equal than rhs by simply looking at numbers or node strucutre"""
    if isinstance(lhs, float): return True
    if isinstance(rhs, float): return False
    if isinstance(lhs, int) and isinstance(rhs, int): return lhs >= rhs
    if not isinstance(lhs, Node): return _is_greater(_to_node(lhs), rhs)
    if not isinstance(rhs, Node): return _is_greater(lhs, _to_node(rhs))
    # TODO: Implement Node comparison on integer valued expressions
    return True


def _add_values(weight1: Union[int, float, Node], weight2: Union[int, float, Node]) -> Union[int, float, Node]:
    """ Helper function to add together two nodes """
    if isinstance(weight1, Node):
        from definitions.NumberSystems import AddNat
        return AddNat(weight1, _to_node(weight2)).generate
    if isinstance(weight2, Node):
        from definitions.NumberSystems import AddNat
        return AddNat(_to_node(weight1), weight2).generate
    return weight1 + weight2


def _sub_values(weight1: Union[int, float, Node], weight2: Union[int, float, Node]) -> Union[int, float, Node]:
    """ Helper function to subtract two nodes """
    if isinstance(weight1, Node):
        from definitions.NumberSystems import SubNat
        return SubNat(weight1, _to_node(weight2)).generate
    if isinstance(weight2, Node):
        from definitions.NumberSystems import SubNat
        return SubNat(_to_node(weight1), weight2).generate
    return weight1 - weight2


def _mul_values(weight1: Union[int, float, Node], weight2: Union[int, float, Node]) -> Union[int, float, Node]:
    """ Helper function to multiply together two nodes """
    if isinstance(weight1, Node):
        from definitions.NumberSystems import MultiplyNat
        return MultiplyNat(weight1, _to_node(weight2)).generate
    if isinstance(weight2, Node):
        from definitions.NumberSystems import MultiplyNat
        return MultiplyNat(_to_node(weight1), weight2).generate
    return weight1 * weight2


def _int_to_node(val: int) -> Node:
    """ Converts integer value to node strucutre """
    if isinstance(val, Node):
        return val

    from definitions.NumberSystems import NaturalNumbers, Zero, SuccessorFunction
    from GraphBuilder import GraphBuilder
    # n ≡ S^n(0)
    zero = Zero().generate.math_object
    succ = SuccessorFunction(zero).operation
    builder = GraphBuilder()
    succ_node = builder.add_node(succ, 1, NaturalNumbers().generate.math_object)
    zero_node = builder.add_node(zero, 0)
    succ_succ_edge = builder.add_edge(succ_node, val - 1, succ_node)
    builder.add_edge_to_slot(succ_node, succ_succ_edge, 0)
    succ_zero_edge = builder.add_edge(zero_node, 1, succ_node)
    builder.add_edge_to_slot(succ_node, succ_zero_edge, 0)

    builder.set_root_node(succ_node)

    return builder.build()


def _to_node(val: Union[int, float, Node]) -> Node:
    """ Wraper function nto convert integer value or node to ode strucutre """
    if isinstance(val, Node):
        return val
    return _int_to_node(val)


# HELPER FUNCTIONS FOR CRM-ALGORITHM
def _evaluate_node(node: Union[int, float, Node], n: int) -> int:
    """ Evaluates a node with common operations on reels and only one object varible """
    if isinstance(node, int):
        return node
    # TODO
    raise NotImplementedError("No evaluation implemented yet")


def _compare_pairing(node1: Node, node2: Node, cycle1_node_ids: Set[int], cycle2_node_ids: Set[int], comparison_func: Callable) -> bool:
    """
    Checks if two given nodes from two cycles are the same under a comparison function.
    To prevent recursive calls on the comparison function (due to cycles) we ignore
    child_nodes that belong to the cycle
    """
    if len(node1.argument_slots) != len(node2.argument_slots):
        return False

    for node1_argument_slot, node2_argument_slot in zip(node1.argument_slots, node2.argument_slots):
        if any(node_id in cycle1_node_ids for node_id in node1_argument_slot.get_pointed_ids) or any(node_id in cycle2_node_ids for node_id in node2_argument_slot.get_pointed_ids):
            # Don't check child nodes in currently checked cycle to prevent recursion errors
            continue

        if not comparison_func(node1_argument_slot, node2_argument_slot):
            return False
    return True


def _lcm_phase_reduction_valid(cycle1: List[Node], cycle2: List[Node], comparison_func: Callable) -> bool:
    """
    Helper function to check if two given cycles are the same using the following algorithm:
    Given two cycles of length a, b lcm reduction checks for [0, 1] & [0', 1', 2']:
    (0 == 0'), (1 == 1'), (0 == 2'), (1 == 0'), (0 == 1'), (1 == 2') => 6 checks
    However there are unnecessary checks: If we know that 0 == 1, then we only need to check
    0 to all [0', 1', 2']. This is in total only 4 checks. In total, we reduce the checks from
    lcm(a, b) to a + b - gcd(a, b)
    """
    # TODO: Cycle length might be variable
    cycle1_length = len(cycle1)
    cycle2_length = len(cycle2)

    if cycle1_length == 0 or cycle2_length == 0:
        return False

    gcd = math.gcd(cycle1_length, cycle2_length)

    groups = [[] for _ in range(gcd)]
    for i in range(cycle1_length):
        groups[i % gcd].append(i)

    pairings = []
    for group in groups:
        if not group:
            continue

        representative = group[0]
        indices = list({(representative + cycle1_length * k) % cycle2_length for k in range(cycle2_length // gcd)})

        # Cycle1 pairings
        old_node1 = cycle1[representative]
        for i in group[0:]:
            new_node1 = cycle1[i]
            pairings.append((old_node1, new_node1))
            old_node1 = new_node1

        # Cycle2 pairings:
        old_node2 = cycle2[indices[0]]
        for i in indices[0:]:
            new_node2 = cycle2[i]
            pairings.append((old_node2, new_node2))
            old_node2 = new_node2

        # Intersectional pairing
        pairings.append((old_node1, old_node2))

    # Compare pairings
    cycle1_ids = {id(node) for node in cycle1}
    cycle2_ids = {id(node) for node in cycle2}
    return not any(not _compare_pairing(node1, node2, cycle1_ids, cycle2_ids, comparison_func) for node1, node2 in pairings)


# CMR
def _boolean_cmr(state1: CycleState, state2: CycleState, comparison_func: Callable[[Union[Node, ArgumentSlot, Edge, Object], Union[Node, ArgumentSlot, Edge, Object]], bool]) -> bool:
    """ Gets boolean cmr return """
    return cmr(state1, state2, comparison_func)[2]


def cmr(state1: CycleState, state2: CycleState, comparison_func: Callable[[Union[Node, ArgumentSlot, Edge, Object], Union[Node, ArgumentSlot, Edge, Object]], bool]) -> Tuple[Union[Node, None], Union[Node, None], bool]:
    """ Runs cmr algorithm reccursively """
    # TODO: Maybe add memory to stop reccursion errors for already compared nodes
    # TODO: Deal with infinites edges; especially if both are infinite, last edge in sequence can also be cyclical running into indexing errors!

    # Termination
    if state1.idx >= len(state1.edge_sequence) and state2.idx >= len(state2.edge_sequence):
        new_node1 = state1.edge_sequence[-1].to_node
        new_node2 = state2.edge_sequence[-1].to_node
        if not comparison_func(new_node1, new_node2):
            return new_node1, new_node2, False
        return None, None, True

    edge1 = state1.edge_sequence[state1.idx]
    edge2 = state2.edge_sequence[state2.idx]

    # Acyclic case
    if not (edge1.cyclical and edge2.cyclical):
        # TODO: Running reccursive check here is overkill, only need to check next layer, reccursion comes form afterward application of cmr in return
        if edge1.cyclical:
            new_node1 = _get_cycle_nodes(edge1.parent_node, edge1.cycle_length)[state1.shift] # Maybe shift + 1 with mod
        else:
            new_node1 = edge1.to_node

        if edge2.cyclical:
            new_node2 = _get_cycle_nodes(edge2.parent_node, edge2.cycle_length)[state2.shift]
        else:
            new_node2 = edge2.to_node

        cmp = comparison_func(new_node1, new_node2)
        if not cmp:
            # UNPACK
            while new_node1.math_object == new_node2.math_object and len(new_node1.argument_slots) == 1 and len(new_node2.argument_slots) == 1:
                new_node1 = new_node1.argument_slots[0].edge_sequence[0].to_node
                new_node2 = new_node2.argument_slots[0].edge_sequence[0].to_node
            return new_node1, new_node2, False
        return None, None, True

    # Check cycles
    un_shifted_cycle1 = _get_cycle_nodes(edge1.parent_node) #, edge1.cycle_length)
    un_shifted_cycle2 = _get_cycle_nodes(edge2.parent_node) #, edge2.cycle_length)
    cycle1 = un_shifted_cycle1[state1.shift:] + un_shifted_cycle1[:state1.shift]
    cycle2 = un_shifted_cycle2[state2.shift:] + un_shifted_cycle2[:state2.shift]

    if not _lcm_phase_reduction_valid(cycle1, cycle2, comparison_func):
        return cycle1[0], cycle2[0], False

    # Get or calculate full length
    len1 = state1.full_cycle_length if state1.full_cycle_length else _mul_values(edge1.weight, edge1.cycle_length)
    len2 = state2.full_cycle_length if state2.full_cycle_length else _mul_values(edge2.weight, edge2.cycle_length)

    # Symmetry
    if not _is_greater(len1, len2):
        node2, node1, valid = cmr(state2, state1, comparison_func)
        return node1, node2, valid

    # Calculate overhang and residu
    overhang = _sub_values(len1, len2)
    if _equal_values(overhang, 0):
        next_state1 = CycleState(edge_sequence=state1.edge_sequence, idx=state1.idx + 1, shift=0)
        next_state2 = CycleState(edge_sequence=state2.edge_sequence, idx=state2.idx + 1, shift=0)
        return cmr(next_state1, next_state2, comparison_func)

    next_state2 = CycleState(edge_sequence=state2.edge_sequence, idx=state2.idx + 1, shift=0)

    # Find and evaluate residu set
    residu_set = set()
    m = edge1.cycle_length
    valid = True
    unvalid_case_node_tuple: set[Tuple[Node, Node]] = set()

    for k in range(1, m + 1):
        n = _evaluate_node(edge1.weight, k) % m
        if n in residu_set:
            continue
        residu_set.add(n)

        shifted_state1 = CycleState(edge_sequence=state1.edge_sequence, idx=state1.idx, shift=(state1.shift + n) % m, full_cycle_length=overhang)
        node1, node2, this_valid = cmr(shifted_state1, next_state2, comparison_func)
        if not this_valid:
            valid = False
            unvalid_case_node_tuple.add((node1, node2))

    if not valid:
        if len(unvalid_case_node_tuple) == 1:
            pair = list(unvalid_case_node_tuple)[0]
            return pair[0], pair[1], False
        return None, None, False

    return None, None, True

def get_unequal_parts_cmr_reduced(expression1: Node, expression2: Node, comparison_func: Callable[[Union[Node, ArgumentSlot, Edge, Object], Union[Node, ArgumentSlot, Edge, Object]], bool]) -> Generator[Union[Tuple[None, None, bool], Tuple[Node, Node, bool]]]:
    """ This function not only returns if two obejcts are equal, but also to what point equality holds. E.g. f(x) != f(y), but f = f => (x, y) """
    if expression1 is expression2:
        yield None, None, True
        return

    if expression1.math_object != expression2.math_object:
        yield expression1, expression2, False
        return

    if len(expression1.argument_slots) != len(expression2.argument_slots):
        yield expression1, expression2, False
        return

    for slot1, slot2 in zip(expression1.argument_slots, expression2.argument_slots):
        # Direct filtering
        if slot1 is slot2:
            continue
        if not slot1.edge_sequence and not slot2.edge_sequence:
            continue

        if (slot1.edge_sequence and not slot2.edge_sequence) or (not slot1.edge_sequence and slot2.edge_sequence):
            yield expression1, expression2, False

        # Cylic modulo reduction
        state_self = CycleState(edge_sequence=list(slot1.edge_sequence))
        state_other = CycleState(edge_sequence=list(slot2.edge_sequence))

        yield cmr(state_self, state_other, comparison_func)

def _more_general_binding(binding1: Tuple[Set, ...], binding2: Tuple[Set, ...]) -> bool:
    """ Returns if the first binding is more general than the other binding by comparing binding quantities (when comparing (A1, A2) whith (B1, B2), where B1 subset of A1 and B2 subset of A2, this is True; False otherwise) """
    if len(binding1) != len(binding2):
        return False

    for b1, b2 in zip(binding1, binding2):
        if not b2.subset_of(b1):
            return False
    return True


def switch_nodes_order(node1: Node, node2: Node) -> Union[None, bool]:
    """ Orders the given two nodes such that the first output is more generall than the second one. Requieres primitive equality """
    if not node1.primitive_eq(node2):
        return None

    switch_orders_flag = None

    obj1 = node1.node_object
    obj2 = node2.node_object

    if obj1.obj_id is obj2.obj_id is None:
        for as1, as2 in zip(node1.argument_slots, node2.argument_slots):
            as1_out_obj = as1.output_object
            as2_out_obj = as2.output_object

            # TODO: Simplify into helper function
            if as1_out_obj.binding_quantity != as2_out_obj.binding_quantity:
                if _more_general_binding(as1_out_obj.binding_quantity, as2_out_obj.binding_quantity):
                    if switch_orders_flag:
                        return None
                    switch_orders_flag = False
                else:
                    if switch_orders_flag is False:
                        return None
                    switch_orders_flag = True

    if obj1.obj_id and obj2.obj_id:
        if obj1.binding_quantity != obj2.binding_quantity:
            if _more_general_binding(obj1.binding_quantity, obj2.binding_quantity):
                if switch_orders_flag:
                    return None
                switch_orders_flag = False
            else:
                if switch_orders_flag is False:
                    return None
                switch_orders_flag = True

    if switch_orders_flag is None: # Unset case
        return False
    return switch_orders_flag


'''def unpack(node1: Node, node2: Node) -> Tuple[Node, Node]:
    """ Unpacks nodes as far as possible to find equality step, if f(A), f(B) this will give A, B """
    if node1.math_object == node2.math_object:
        if'''
