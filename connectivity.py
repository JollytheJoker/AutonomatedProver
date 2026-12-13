from dataclasses import replace
import time
from itertools import product
from typing import Dict, Tuple, List, Union, Generator, Any

import tqdm

from CommonStatements import transitiv
from ExpressionTree import Node
from Prover import Prover
from Statement import Property, LogicalOperation, Relation, Statement
from definitions import BanachFixpointTheorem, functions, NumberSystems, setTheory, Topology
from definitions.NumberSystems import NatLeq, Integers
from definitions.Topology import Continous, AccumulationPoint, OpenNeighbourhood, DiscreteTopology
from definitions.functions import Composition, Injective, Surjective, EquivalenceClass, AsymmetricRelation
from definitions.properties import DefinitionGenerator, unpack
from MObject import Set, Function, Object, Quantor
from definitions.setTheory import SetEqual, PreimageSet


def get_dependencies():
    """ This function will unpack all the properties and operations and looks at the definitions if they use and other properties or definitions to build a dependency graph """
    direct_dependencies = {}
    for prop in properties:
        direct_dependencies[prop.__name__] = set()
        try:
            prop_instance = prop(*prop.get_example_input())
            definition = prop_instance.definition()

            for node in definition.get_nodes():
                if isinstance(node.node_function, Property):
                    new_name = node.node_function.__class__.__name__
                elif isinstance(node.node_function, LogicalOperation):
                    new_name = node.node_function.name
                elif isinstance(node.node_function, Relation):
                    new_name = node.node_function.name
                else:
                    continue
                direct_dependencies[prop.__name__].add(new_name)
                if not new_name in direct_dependencies.keys():
                    direct_dependencies[new_name] = set()

        except Exception as e:
            print(f'Issue with {prop}, exception: {e}')

    # Iterate direct dependencies and add indirect dependecies until there is no change (transitive closure)
    global_dependencies = direct_dependencies.copy()
    change = True

    while change:
        change = False
        for key, dependencies in global_dependencies.items():
            expanded_version = dependencies.copy()

            for dependency_class in dependencies:
                expanded_version |= global_dependencies[dependency_class]

            if expanded_version != dependencies:
                global_dependencies[key] = expanded_version
                change = True

    return global_dependencies


def visualize_dependencies(dependency_dict: Dict[type, set[type]]):
    import networkx as nx
    from networkx.drawing.nx_agraph import to_agraph
    import webbrowser
    import os
    # Source & idea: https://networkx.org/documentation/stable/reference/classes/digraph.html
    G = nx.DiGraph()

    for name, dependencies in dependency_dict.items():
        G.add_node(name)

        for dependency in dependencies:
            G.add_edge(name, dependency)

    A = to_agraph(G)

    # Graph layout
    A.graph_attr.update(
        rankdir="BT",
        nodesep="0.05",
        ranksep="2",
        overlap="false",
    )

    A.layout("dot")
    A.draw("dependencies.svg")

    webbrowser.open("file://" + os.path.abspath("dependencies.svg"))

def generate_possible_operation_combinations(prop: type[Property], operation: type[DefinitionGenerator]):
    """
    This function will inspect one property regarding a given operation
    We first get two instances of the same property statement (e.g., Continous)
    Note: If there are multiple returned objects for instance creation, we also inspect fixed cases or special realtions between objects (e.g., Continous(f: X -> Y, ...) & Continous(g: Z -> W, ...), where Y = Z would be a special case)
    Then we try to combine the objects created using the given operations (e.g., composition: g(f))
    In the last step we generate the original property under the newly connected objects.
    """
    instance1_input = prop.get_example_input()
    instance2_input = prop.get_example_input()
    prop_sets = {s for s in instance1_input if isinstance(s, Set)} | {s for s in instance2_input if isinstance(s, Set)}
    prop_functions = {f for f in instance1_input if isinstance(f, Function)} | {f for f in instance2_input if isinstance(f, Function)}

    operation_input = operation.get_example_input()
    operation_sets = {s for s in operation_input if isinstance(s, Set)}
    operation_functions = {f for f in operation_input if isinstance(f, Function)}

    # Generate statements for all possible input-mappings
    input_set_mappings = [set(zip(values, list(operation_sets))) for values in product(list(prop_sets), repeat=len(operation_sets))]
    if not input_set_mappings:
        input_set_mappings = [set()]
    input_function_mappings = [set(zip(values, list(operation_functions))) for values in product(list(prop_functions), repeat=len(operation_functions))]
    if not input_function_mappings:
        input_function_mappings = [set()]

    for i, input_mapping in enumerate([input_set | input_function for input_set, input_function in product(input_set_mappings, input_function_mappings)]):
        # Generate all binary_equivalences
        binary_equivalences: Dict[Set, Set] = {}
        def add_binary_equivalence(_set1: Set, _set2: Set, target_dict: Dict[Set, Set]) -> None:
            """ Adds all necessary equivalences given two sets """
            # WLOG: _set1.bindnig_quantity >= _set2.bidnding_quantity
            if len(_set2.binding_quantity) > len(_set1.binding_quantity):
                add_binary_equivalence(_set2, _set1, target_dict)
                return

            target_dict[_set1] = _set2
            match len(_set2.binding_quantity):
                # len_set2 == 0: No extra steps required
                case 0:
                    return
                # len_set2 == 1: binding2[0] <-> Set(*binding1)
                case 1:
                    upper_set2 = _set2.binding_quantity[0]
                    upper_set1 = Set(binding_quantity=_set1.binding_quantity) if len(_set1.binding_quantity) > 1 else _set1.binding_quantity[0]
                    add_binary_equivalence(upper_set1, upper_set2, target_dict)
                case _:
                    if len(_set1.binding_quantity) == len(_set2.binding_quantity):
                        for sb1, sb2 in zip(_set1.binding_quantity, _set2.binding_quantity):
                            add_binary_equivalence(sb1, sb2, target_dict)
                    else:
                        # This isn't added yet (there are multiple ways to connect (XxYxZ) and (UxV) (e.g., XxY <-> U & Z <-> V)
                        return

        for obj1, obj2 in input_mapping:
            if isinstance(obj1, Function) and isinstance(obj2, Function):
                add_binary_equivalence(obj1.binding_quantity[0], obj2.binding_quantity[0], binary_equivalences)
                add_binary_equivalence(obj1.binding_quantity[1], obj2.binding_quantity[1], binary_equivalences)
            elif isinstance(obj1, Set) and isinstance(obj2, Set):
                add_binary_equivalence(obj1, obj2, binary_equivalences)

        # Resolve equivalence_classes
        equivalence_classes: List[set[Set]] = []
        for item1, item2 in binary_equivalences.items():
            for j, equivalence_class in enumerate(equivalence_classes):
                if item1 in equivalence_class or item2 in equivalence_class:
                    equivalence_classes[j].add(item1)
                    equivalence_classes[j].add(item2)
                    break
            else:
                equivalence_classes.append({item1, item2})

        # Choose canonical representatives (we always want to choose one of the representatives with the largest binding_quantity
        equivalence_classes_representatives = {sorted(list(equivalence_class), key=lambda x: len(x.binding_quantity))[-1]: equivalence_class for equivalence_class in equivalence_classes}

        # Check that equivalence classes with representatives aren't cyclic (so recursion prevention)
        cyclical = False
        representative_bindings = set()
        for representative in equivalence_classes_representatives.keys():
            representative_bindings |= set(representative.get_every_binding())
        for equivalence_class in equivalence_classes_representatives.values():
            if any(element in representative_bindings for element in equivalence_class):
                cyclical = True
                break
        if cyclical:
            continue

        def canon(_set: Set) -> Set:
            """ Returns according representative of equivalence class """
            for key, value in equivalence_classes_representatives.items():
                if _set in value:
                    return key
            return _set

        def canon_representative(_set: Set) -> Set:
            # We know that _set is representative (no canon of self needed), but we need to canon the binding
            new_binding = []
            for binding in _set.binding_quantity:
                new_binding.append(canon_representative(canon(binding)))
            return replace(_set, binding_quantity=tuple(new_binding))

        # Canonicalize representatives using equivalence classes
        final_equivalence_class_representatives = {}
        for representative, equivalence_class in equivalence_classes_representatives.items():
            new_representative = canon_representative(representative)
            if representative != new_representative:
                final_equivalence_class_representatives[new_representative] = equivalence_class

        # Replace all objects using the equivalence classes
        def canon_object(_obj: Object) -> Union[Set, Function, Object]:
            if isinstance(_obj, Set):
                for key, value in final_equivalence_class_representatives.items():
                    if _obj in value:
                        return key
                # Otherwise, we want to iterate over the binding_quantity
                new_binding_quantity = []
                for binding in _obj.binding_quantity:
                    new_binding_quantity.append(canon_object(binding))
                canon_obj = Set(binding_quantity=tuple(new_binding_quantity), nested_depth=_obj.nested_depth, quantor=_obj.quantor, indexed_elements=_obj.indexed_elements)

            elif isinstance(_obj, Function):
                new_binding = (canon_object(_obj.binding_quantity[0]), canon_object(_obj.binding_quantity[1]))
                canon_obj = Function(binding_quantity=new_binding, quantor=_obj.quantor, desired_input_types=_obj.desired_input_types)

            else:
                return _obj

            if canon_obj == _obj:
                return _obj

            idless_hash = canon_obj.idless_hash()
            if canon_obj.idless_hash() in idless_canon.keys():
                return idless_canon[idless_hash]
            idless_canon[idless_hash] = canon_obj
            return canon_obj

        idless_canon: Dict[id, Union[Set, Function]] = {}
        canonalized_input_mapping = {canon_object(mapping[1]) : mapping for mapping in input_mapping}

        new_input1 = []
        for input1 in instance1_input:
            input_mapped_input1 = next((key for key, value in canonalized_input_mapping.items() if input1 == value[0]), None)
            if input_mapped_input1 is not None:
                new_input1.append(input_mapped_input1)
            else:
                new_input1.append(canon_object(input1))

        new_input2 = []
        for input2 in instance2_input:
            input_mapped_input2 = next((key for key, value in canonalized_input_mapping.items() if input2 == value[0]), None)
            if input_mapped_input2 is not None:
                new_input2.append(input_mapped_input2)
            else:
                new_input2.append(canon_object(input2))

        new_operation_input = []
        for op_input in operation_input:
            input_mapped_op_input = next(
                (key for key, value in canonalized_input_mapping.items() if op_input == value[1]), None)
            if input_mapped_op_input is not None:
                new_operation_input.append(input_mapped_op_input)
            else:
                new_operation_input.append(canon_object(op_input))

        try:
            instance1 = prop(*new_input1)
            instance2 = prop(*new_input2)
            instance_operation = operation(*new_operation_input)
        except BaseException:
            # Nothing to worry about, since sometimes the object creation does not work out, eventhough mapping was applied
            continue

        # Naive approach to generate the property using the operation result (through raugh combinatorics) [NOT USED ANYMORE]
        def generate_property_inputs_naive(set_objects: set[Set], function_objects: set[Function], additional_object: Union[Set, Function], forced_types: List[type[Set | Object]]) -> Generator[tuple[Any, ...], None, None]:
            available = {
                Set: set_objects | ({additional_object} if isinstance(additional_object, Set) else set()),
                Function: function_objects | ({additional_object} if isinstance(additional_object, Function) else set()),
            }

            possible_objects_at_index = [available[forced_type] for forced_type in forced_types]

            for combination in product(*possible_objects_at_index):
                # We require using the newly generated object (additional object)
                if additional_object in combination:
                    yield combination

        def filtered_inputs(desired_input_object: Object, determinations: Dict[Set, Set]):
            if isinstance(desired_input_object, Set):
                return {s for s in new_sets if passes_determinations(desired_input_object, s, determinations)}

            if isinstance(desired_input_object, Function):
                res = {f for f in new_functions if passes_determinations(desired_input_object.binding_quantity[0], f.binding_quantity[0], determinations) and passes_determinations(desired_input_object.binding_quantity[1], f.binding_quantity[1], determinations)}
                return res
            return None

        def passes_determinations(input_set: Set, sample_set: Set, determinations: Dict[Set, Set]):
            if input_set in determinations.keys():
                return sample_set.subset_of(determinations[input_set])

            # Special case
            if len(input_set.binding_quantity) == 0:
                return True

            if len(input_set.binding_quantity) != len(sample_set.binding_quantity):
                return False

            # Also compare binding_quantities
            return not any(not passes_determinations(input_binding, sample_binding, determinations) for input_binding, sample_binding in zip(input_set.binding_quantity, sample_set.binding_quantity))

        new_prop_sets = {s for s in new_input1 if isinstance(s, Set)} | {s for s in new_input2 if isinstance(s, Set)}
        new_prop_functions = {f for f in new_input1 if isinstance(f, Function)} | {f for f in new_input2 if isinstance(f, Function)}
        generated = instance_operation.generate
        generated_unpacked = unpack(generated)
        new_sets = new_prop_sets | {generated_unpacked} if isinstance(generated_unpacked, Set) else new_prop_sets
        new_functions = new_prop_functions | {generated_unpacked} if isinstance(generated_unpacked, Function) else new_prop_functions

        def build_possible_input(desired_inputs: List[Union[Set, Function]], input_list: List[Union[Set, Function]] = None):
            if input_list is None:
                input_list = []

            #breakpoint()
            if len(desired_inputs) <= len(input_list):
                yield input_list
                return

            # Build determinations
            determinations: Dict[Set, Set] = {}
            for k in range(len(input_list)):
                desired_obj, input_obj = desired_inputs[k], input_list[k]
                if isinstance(desired_obj, Function) and isinstance(input_obj, Function):
                    add_binary_equivalence(desired_obj.binding_quantity[0], input_obj.binding_quantity[0], determinations)
                    add_binary_equivalence(desired_obj.binding_quantity[1], input_obj.binding_quantity[1], determinations)
                elif isinstance(desired_obj, Set) and isinstance(input_obj, Set):
                    add_binary_equivalence(desired_obj, input_obj, determinations)

            # Apply determinations filter
            for possible_input in filtered_inputs(desired_inputs[len(input_list)], determinations):
                yield from build_possible_input(desired_inputs, input_list + [possible_input])

        # Build all possible input lists not using the naive approach (cuts from ~250,000 to ~9,000, ~28x improvement)
        for _input_list in build_possible_input(prop.get_example_input()):
            if generated_unpacked not in _input_list:
                continue

            # Replace a node object with correct node
            possible_input_list = []
            for input_object in _input_list:
                if input_object == generated_unpacked:
                    possible_input_list.append(generated)
                else:
                    possible_input_list.append(input_object)

            try:
                yield (instance1, instance2), prop(*possible_input_list)
            except Exception as e:
                pass



properties: set[type[Property]] = BanachFixpointTheorem.PROPERTIES | functions.PROPERTIES | NumberSystems.PROPERTIES | setTheory.PROPERTIES | Topology.PROPERTIES
generators: set[type[DefinitionGenerator]] = BanachFixpointTheorem.GENERATORS | functions.GENERATORS | NumberSystems.GENERATORS | setTheory.GENERATORS | Topology.GENERATORS

dependencies = get_dependencies()

# Inner connectivity:
resulting_statements = 0
for property_class in tqdm.tqdm(properties):
    if property_class is AccumulationPoint:
        continue

    for generator_class in generators:
        try:
            for given_statements, goal in generate_possible_operation_combinations(property_class, generator_class):
                resulting_statements += 1
        except Exception as e:
            pass
            #print(f'ISSUE: {e} on {property_class.__name__}, {generator_class.__name__}')

print(resulting_statements)




