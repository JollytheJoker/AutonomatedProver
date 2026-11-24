from dataclasses import replace
from statistics import quantiles
from typing import List, Tuple, Union
from Statement import Statement, LogicalOperation, MetaObject, Bool, create_shadow_version, generate_ac_invariants, \
    OPERATION_PROPERTIES, OperationProperties, Relation, Property
from MObject import Set, Quantor, Function
from ExpressionTree import Node
from definitions.properties import *
from definitions.setTheory import ConditionedSet, PreimageSet, SingleElementSet


class Graph(DefinitionGenerator):
    def __init__(self, function):
        instance_check_and_exception_raise(function, Function)
        self.function = to_statement(function)

    def __str__(self):
        return f"Graph({self.function}"

    @cached_property
    def generate(self):
        """ {(x, f(x)) | x in f.domain} """
        domain = self.function.node_function.node_object.domain


class Identity(FunctionDefinitionGenerator):
    def __init__(self, input_set):
        instance_check_and_exception_raise(input_set, Set)
        self.input_set = to_statement(input_set)

    def __str__(self):
        return f"id_{self.input_set}"

    @cached_property
    def operation(self) -> Function:
        return Function(binding_quantity=(unpack(self.input_set), unpack(self.input_set)), association='id')

    def __call__(self, x) -> Tuple[Statement, Statement]:
        instance_check_and_exception_raise(x, Set)
        if not (unpack(x).subset_of(unpack(self.input_set)) and unpack(x).nested_depth != 0):
            raise Exception(f"Argument {x} must be an element of {self.input_set}")
        return Statement(Node(self.operation)(unpack(x))), to_statement(x)


class RestrictedFunction(FunctionDefinitionGenerator):
    def __init__(self, function, restriction_set):
        instance_check_and_exception_raise(function, Function)
        self.function = to_statement(function)

        instance_check_and_exception_raise(restriction_set, Set)
        self.restriction_set = to_statement(restriction_set)
        if not unpack(restriction_set).subset_of(unpack(function).domain):
            raise Exception(f"Restriction set must be subset of function's domain")

    def __str__(self):
        return f"{self.function}|_{self.restriction_set}"

    @cached_property
    def operation(self) -> Function:
        return Function(binding_quantity=(unpack(self.restriction_set), unpack(self.function).codomain))

    def __call__(self, x) -> Tuple[Statement, None]:
        instance_check_and_exception_raise(x, Set)
        if not (unpack(x).subset_of(unpack(self.restriction_set)) and unpack(x).nested_depth != 0):
            raise Exception(f"Argument {x} must be an element of {self.restriction_set}")

        return Statement(Node(unpack(self.function))(x)), None


class Injective(Property):
    def __init__(self, function):
        instance_check_and_exception_raise(function, Function)
        self.function = to_statement(function)

    def __str__(self):
        return f"Injective({self.function})"

    def definition(self) -> Statement:
        """ for all x1, x2 in domain : f(x1) = f(x2) => x1 = x2 """
        domain = unpack(self.function).domain
        x1 = Set(binding_quantity=(domain, ), quantor=Quantor.FORALL, nested_depth=0)
        x2 = Set(binding_quantity=(domain, ), quantor=Quantor.FORALL, nested_depth=0)

        f_node = Node(unpack(self.function))
        lhs = Statement(Relation.EQUAL, Statement(f_node(x1)), Statement(f_node(x2)))
        rhs = Statement(Relation.EQUAL, to_statement(x1), to_statement(x2))
        return Statement(LogicalOperation.IMPLIES, lhs, rhs)


class Surjective(Property):
    def __init__(self, function):
        instance_check_and_exception_raise(function, Function)
        self.function = to_statement(function)

    def __str__(self):
        return f"Surjective({self.function})"

    def definition(self) -> Statement:
        """ for all y in codomain exists x in domain: f(x) = y """
        # TODO: Quantor sequence
        y = Set(binding_quantity=(unpack(self.function).codomain, ), quantor=Quantor.FORALL, nested_depth=0)
        x = Set(binding_quantity=(unpack(self.function).domain, ), quantor=Quantor.EXISTS, nested_depth=0)
        return Statement(Relation.ELEMENTOF, Statement(Node(unpack(self.function))(x)), to_statement(y))


class Bijective(Property):
    def __init__(self, function):
        instance_check_and_exception_raise(function, Function)
        self.function = to_statement(function)

    def __str__(self):
        return f"Bijective({self.function})"

    def definition(self) -> Statement:
        """ both in- and surjective"""
        return Statement(LogicalOperation.AND, Injective(self.function).definition(), Surjective(self.function).definition())


class LeftInverse(Property):
    def __init__(self, left_inverse, function):
        instance_check_and_exception_raise(left_inverse, Function)
        self.left_inverse = to_statement(left_inverse)

        instance_check_and_exception_raise(function, Function)
        self.function = to_statement(function)

        function_domain = unpack(function).domain
        function_codomain = unpack(function).codomain

        if not function_codomain.subset_of(unpack(left_inverse).domain):
            raise Exception(f"Functions codomain must be subset of left_inverse domain")
        if not unpack(left_inverse).codomain == function_domain:
            raise Exception(f"Functions domain must be the same as left_inverse codomain")

    def __str__(self):
        return f"{self.left_inverse}({self.function})=id"

    def definition(self) -> Statement:
        """ left_inverse(function) = id_x """
        id_x = Identity(unpack(self.function).domain)
        lhs = Statement(Node(unpack(self.left_inverse))(unpack(self.function)))
        return Statement(LogicalOperation.AND,
                         Statement(LogicalOperation.EQUAL, lhs, to_statement(id_x.operation)),
                         id_x.generate[1])


class RightInverse(Property):
    def __init__(self, right_inverse, function):
        instance_check_and_exception_raise(right_inverse, Function)
        self.right_inverse = to_statement(right_inverse)

        instance_check_and_exception_raise(function, Function)
        self.function = to_statement(function)

        function_domain = unpack(function).domain
        function_codomain = unpack(function).codomain

        if not unpack(right_inverse).codomain.subset_of(function_domain):
            raise Exception(f"Right inverse's codomain must be subset of function's domain")
        if not unpack(right_inverse).domain == function_codomain:
            raise Exception(f"Function's domain must be the same as the right_inverse codomain")

    def __str__(self):
        return f"{self.function}({self.right_inverse})=id"

    def definition(self) -> Statement:
        """ function(right_inverse) = id_y """
        id_y = Identity(unpack(self.function).codomain)
        lhs = Statement(Node(unpack(self.function))(unpack(self.right_inverse)))
        return Statement(LogicalOperation.AND,
                         Statement(LogicalOperation.EQUAL, lhs, to_statement(id_y.operation)),
                         id_y.generate[1])


class InverseFunction(Property):
    def __init__(self, original_function, inverse):
        instance_check_and_exception_raise(original_function, Function)
        self.function = to_statement(original_function)

        instance_check_and_exception_raise(inverse, Function)
        self.inverse = to_statement(inverse)

        if unpack(original_function).domain != unpack(inverse).codomain:
            raise Exception(f"The domain of the function must be the same as the codomain of the inverse")
        if unpack(original_function).codomain != unpack(inverse).domain:
            raise Exception(f"The codomain of the function must be same as the domain of the inverse")

    def __str__(self):
        return f"{self.function}^-1"

    def definition(self) -> Statement:
        """ Bijective(inverse) and LeftInverse(inverse, function) and RightInverse(inverse, function) """
        return Statement(LogicalOperation.AND, Bijective(self.inverse).definition(), Statement(LogicalOperation.AND, LeftInverse(self.inverse, self.function).definition(), RightInverse(self.inverse, self.function).definition()))


class Faser(DefinitionGenerator):
    def __init__(self, input_function, element):
        instance_check_and_exception_raise(input_function, Function)
        self.function = to_statement(input_function)

        instance_check_and_exception_raise(element, Set)
        self.element = to_statement(element)

        if not unpack(element).variable:
            raise Exception("Element is not a variable")

        # element in codomain of function
        if not unpack(element).binding_quantity[0].subset_of(unpack(input_function).codomain):
            raise Exception("The element does not lie in the codomain of the function")

    def __str__(self):
        return f"Fazer({self.function}, {self.element})"

    @cached_property
    def generate(self) -> Tuple[Object, Statement]:
        """ Preimage of f for {element} """
        element_set, condition1 = SingleElementSet(self.element)
        preimage, condition2 = PreimageSet(element_set, self.function)
        return preimage, Statement(LogicalOperation.AND, condition1, condition2)


class Fixpoint(Property):
    def __init__(self, input_function, element):
        instance_check_and_exception_raise(input_function, Function)
        self.function = to_statement(input_function)

        if not unpack(input_function).domain == unpack(input_function).codomain:
            raise Exception("Function's codomain must be its domain")

        instance_check_and_exception_raise(element, Set)
        self.element = to_statement(element)

        if not unpack(element).variable:
            raise Exception("Element is not a variable")

        # element in codomain of function
        if not unpack(element).binding_quantity[0].subset_of(unpack(input_function).codomain):
            raise Exception("The element does not lie in the codomain of the function")

    def __str__(self):
        return f"{self.function}({self.element})={self.element}"

    def definition(self) -> Statement:
        """ f(x) = x """
        return Statement(Relation.EQUAL, Statement(Node(unpack(self.function))(unpack(self.element))), self.element)


class RelateUnderRelation(Property):
    """ Checks if elemnent1 Relation element2 """
    def __init__(self, relation_set, element1, element2):
        instance_check_and_exception_raise(relation_set, Set)
        self.relation_set = to_statement(relation_set)
        if len(unpack(relation_set).bindinding_quantity) != 2:
            raise Exception("Relation set is not a binary relation")

        instance_check_and_exception_raise(element1, Set)
        self.element1 = to_statement(element1)
        if not unpack(element1).variable:
            raise Exception(f"Element 1 {self.element1} must be a variable")

        instance_check_and_exception_raise(element2, Set)
        self.element2 = to_statement(element2)
        if not unpack(element2).variable:
            raise Exception(f"Element 2 {self.element2} must be a variable")

        binding = unpack(relation_set).binding_quantity
        if unpack(element1).subset_of(binding[0]) or unpack(element2).subset_of(binding[1]):
            raise Exception(f"Element 1 {element1} or element 2 {element2} don't lie in correct sets for relation")

    def __str__(self):
        return f"{self.element1}{self.relation_set}{self.element2}"

    def definition(self) -> Statement:
        """ xRy <=> (x, y) in R """
        return Statement(Relation.ELEMENTOF, to_statement(Set(binding_quantity=unpack(self.relation_set).binding_quantity, indexed_elements=(unpack(self.element1), unpack(self.element2)), quantor=Quantor.DEFINE)), self.relation_set)


class DomainRelation(DefinitionGenerator):
    def __init__(self, relation_set):
        instance_check_and_exception_raise(relation_set, Set)
        self.relation_set = to_statement(relation_set)
        if len(unpack(relation_set).bindinding_quantity) != 2:
            raise Exception("Relation set is not a binary relation")

    def __str__(self):
        return f"dom({self.relation_set})"

    @cached_property
    def generate(self) -> Tuple[Node, Statement]:
        """ dom(R) = {x in X | exists y in Y: xRy} """
        binding = unpack(self.relation_set).binding_quantity
        y = Set(binding_quantity=(binding[1], ), nested_depth=0, quantor=Quantor.EXISTS)
        return ConditionedSet(binding[0], RelateUnderRelation(self.relation_set, x, y)).generate


class CodomainRelation(DefinitionGenerator):
    def __init__(self, relation_set):
        instance_check_and_exception_raise(relation_set, Set)
        self.relation_set = to_statement(relation_set)
        if len(unpack(relation_set).bindinding_quantity) != 2:
            raise Exception("Relation set is not a binary relation")

    def __str__(self):
        return f"ran({self.relation_set})"

    @cached_property
    def generate(self) -> Tuple[Node, Statement]:
        """ ran(R) = {y in Y | exists x in X: xRy} """
        binding = unpack(self.relation_set).binding_quantity
        x = Set(binding_quantity=(binding[0], ), nested_depth=0, quantor=Quantor.EXISTS)
        return ConditionedSet(binding[1], RelateUnderRelation(self.relation_set, x, y)).generate


class DiagonalRelation(DefinitionGenerator):
    def __init__(self, input_set):
        instance_check_and_exception_raise(input_set, Set)
        self.input_set = to_statement(input_set)

    def __str__(self):
        return f"\Delta_{self.input_set}"

    @cached_property
    def generate(self) -> Tuple[Object, Statement]:
        """ \Delta_X = {(x, x) | x in X} """
        X = unpack(self.input_set)
        diagonal_relation = Set(binding_quantity=(X, X))
        # y in \Delta_x <=> y[0] = y[1]
        return diagonal_relation, Statement(LogicalOperation.DOUBLEARROW, Statement(Relation.ELEMENTOF, y, to_statement(diagonal_relation)), Statement(Relation.EQUAL, y[0], y[1]))


class InverseRelation(DefinitionGenerator):
    def __init__(self, relation_set):
        instance_check_and_exception_raise(relation_set, Set)
        self.relation_set = to_statement(relation_set)
        if len(unpack(relation_set).bindinding_quantity) != 2:
            raise Exception("Relation set is not a binary relation")

    def __str__(self):
        return f"{self.relation_set}^-1"

    @cached_property
    def generate(self) -> Tuple[Object, Statement]:
        """ R^-1 = {y in Y, x in X | xRy}"""
        unpacked: Set = unpack(self.relation_set)
        binding_set = replace(unpacked, binding_quantity=(unpacked.binding_quantity[1], unpacked.binding_quantity[0]))
        return ConditionedSet(binding_set, RelateUnderRelation(self.relation_set, z[0], z[1])).generate


# TODO: Continue (Komposition, Reflexion, Irreflexive, Symmetric, Antisymmetric, Asymmetric, transitiv)
class ComposedRelation(DefinitionGenerator):
    def __init__(self, relation_set1, relation_set2):
        instance_check_and_exception_raise(relation_set1, Set)
        self.relation_set1 = to_statement(relation_set1)
        if len(unpack(relation_set1).binding_quantity) != 2:
            raise Exception("Relation set is not a binary relation")

        self.X = unpack(relation_set1).binding_quantity[0]
        self.Y = unpack(relation_set1).binding_quantity[1]

        instance_check_and_exception_raise(relation_set2, Set)
        self.relation_set2 = to_statement(relation_set2)
        if len(unpack(relation_set2).binding_quantity) != 2:
            raise Exception("Relation set is not a binary relation")

        if self.Y != unpack(relation_set2).binding_quantity[0]:
            raise Exception("Composed relations domain and comdomain don't match up")
        self.Z = unpack(relation_set2).binding_quantity[1]

    def __str__(self):
        return f'CompositionRelation({self.relation_set1}, {self.relation_set2})'

    @cached_property
    def generate(self) -> Tuple[Node, Statement]:
        """ S \circ R = {(x, z) in X x Z | exsits y in Y: xRy and ySz} for R subsetq (X, Y), S subsetq (Y, Z) """
        pass

class EquivalenceRelation(Property):
    def __init__(self):



