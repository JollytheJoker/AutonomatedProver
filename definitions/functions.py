from dataclasses import replace
from statistics import quantiles
from typing import List, Tuple, Union
from Statement import Statement, LogicalOperation, MetaObject, Bool, create_shadow_version, generate_ac_invariants, \
    OPERATION_PROPERTIES, OperationProperties, Relation, Property
from MObject import Set, Quantor, Function
from ExpressionTree import Node
from definitions.properties import *
from definitions.setTheory import ConditionedSet, PreimageSet, SingleElementSet, NotEmptySet

_OPERATION_DEFINITIONS: Dict[Tuple[type, Tuple[Set, ...]], Function] = {}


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
        # TODO

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        any function
        """
        X, Y = Set(), Set()
        return (Function(binding_quantity=(X, Y)), )

class Composition(DefinitionGenerator):
    def __init__(self, func1, func2):
        instance_check_and_exception_raise(func1, Function)
        self.func1 = to_statement(func1)

        instance_check_and_exception_raise(func2, Function)
        self.func2 = to_statement(func2)

        # Check func1: X->Y, func2: Z->W (Y=Z)
        if not unpack(func1).binding_quantity[1].subset_of(unpack(func2).binding_quantity[0]):
            raise Exception(f"{self.func1}'s codomains isn't a subset of {self.func2}'s domain")

    def __str__(self):
        return f"{self.func2} ○ {self.func1}"

    @cached_property
    def generate(self) -> Node:
        """ self.func2(self.func1) """
        if isinstance(reduce(self.func1), Node):
            func1_node = self.func1
        else:
            func1_node = Node(unpack(self.func1))

        if isinstance(reduce(self.func2), Node):
            func2_node = self.func2
        else:
            func2_node = Node(unpack(self.func2))

        return func2_node.insert_argument(func1_node)

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        f: X -> Y
        g: Y -> Z
        """
        X, Y, Z = Set(), Set(), Set()
        f = Function(binding_quantity=(X, Y))
        g = Function(binding_quantity=(Y, Z))
        return f, g

class Identity(FunctionDefinitionGenerator):
    def __init__(self, input_set):
        instance_check_and_exception_raise(input_set, Set)
        self.input_set = to_statement(input_set)

    def __str__(self):
        return f"id_{self.input_set}"

    @cached_property
    def operation(self) -> Function:
        try:
            return _OPERATION_DEFINITIONS[(Identity, (unpack(self.input_set), ))]
        except KeyError:
            res = Function(binding_quantity=(unpack(self.input_set), unpack(self.input_set)), association='id')
            _OPERATION_DEFINITIONS[(Identity, (unpack(self.input_set), ))] = res
            return res

    def __call__(self, x) -> Statement:
        instance_check_and_exception_raise(x, Set)
        if not (unpack(x).subset_of(unpack(self.input_set)) and unpack(x).nested_depth != 0):
            raise Exception(f"Argument {x} must be an element of {self.input_set}")
        return to_statement(x)

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        return (Set(), )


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
        binding = (unpack(self.restriction_set), unpack(self.function).codomain)
        try:
            return _OPERATION_DEFINITIONS[(type(self), binding)]
        except KeyError:
            res = Function(binding_quantity=binding)
            _OPERATION_DEFINITIONS[(type(self), binding)] = res
            return

    def __call__(self, x) -> Tuple[Statement, None]:
        instance_check_and_exception_raise(x, Set)
        if not (unpack(x).subset_of(unpack(self.restriction_set)) and unpack(x).nested_depth != 0):
            raise Exception(f"Argument {x} must be an element of {self.restriction_set}")

        return Statement(Node(unpack(self.function))(x)), None

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        any function X -> Y
        any subset of X
        """
        X, Y = Set(), Set()
        f = Function(binding_quantity=(X, Y))
        A = Set(binding_quantity=(X, ))
        return f, A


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

        if isinstance(reduce(self.function), Node):
            f_node = reduce(self.function)
        else:
            f_node = Node(reduce(self.function))
        lhs = Statement(Relation.EQUAL, Statement(f_node.insert_argument(x1)), Statement(f_node.insert_argument(x2)))
        rhs = Statement(Relation.EQUAL, to_statement(x1), to_statement(x2))
        return Statement(LogicalOperation.IMPLIES, lhs, rhs)

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        return (Function(binding_quantity=(Set(), Set())), )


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
        return Statement(Relation.ELEMENTOF, Statement(Node(unpack(self.function)).insert_argument(x)), to_statement(y))

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        return (Function(binding_quantity=(Set(), Set())), )

class Bijective(Property):
    def __init__(self, function):
        instance_check_and_exception_raise(function, Function)
        self.function = to_statement(function)

    def __str__(self):
        return f"Bijective({self.function})"

    def definition(self) -> Statement:
        """ both in- and surjective"""
        return Statement(LogicalOperation.AND, Injective(self.function).definition(), Surjective(self.function).definition())

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        return (Function(binding_quantity=(Set(), Set())), )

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
        id_x = Identity(get_domain(self.function))
        lhs = Statement(Node(unpack(self.left_inverse)).insert_argument(unpack(self.function)))
        return Statement(Relation.EQUAL, lhs, to_statement(id_x.operation))

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        left_inverse: any function Y->X
        function: any function X-> Y
        """
        X, Y = Set(), Set()
        return Function(binding_quantity=(Y, X)), Function(binding_quantity=(X, Y))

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
        rhs = Statement(Node(unpack(self.function)).insert_argument(unpack(self.right_inverse)))
        return Statement(Relation.EQUAL, rhs, to_statement(id_y.operation))

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        right_inverse: any function Y->X
        function: any function X-> Y
        """
        X, Y = Set(), Set()
        return Function(binding_quantity=(Y, X)), Function(binding_quantity=(X, Y))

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

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        inverse: any function X->X
        function: any function X->X
        """
        X = Set()
        return Function(binding_quantity=(X, X)), Function(binding_quantity=(X, X))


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
    def generate(self) -> Node:
        """ Preimage of f for {element} """
        element_set = SingleElementSet(self.element).generate
        return PreimageSet(element_set, self.function).generate

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        any function: X->Y
        any element in Y
        """
        X, Y = Set(), Set()
        f = Function(binding_quantity=(X, Y))
        el = Set(binding_quantity=(Y, ), nested_depth=0)
        return f, el

class Fixpoint(Property):
    def __init__(self, function, point):
        instance_check_and_exception_raise(function, Function)
        self.function = to_statement(function)

        if get_domain(function) != get_codomain(function):
            raise Exception(f'{function} is not a self-image')

        instance_check_and_exception_raise(point, Set)
        self.point = to_statement(point)

        if not unpack(point).variable or not unpack(point).subset_of(get_domain(self.function)):
            raise Exception(f'{point} is not an element of the domain of {function}')

    def __str__(self):
        return f'{self.function.node_function.insert_argument(unpack(self.point))} = {self.point}'

    def definition(self) -> Statement:
        """ f(x) = x """
        return Statement(Relation.EQUAL, Statement(self.function.node_function.insert_argument(unpack(self.point))), self.point)

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        any function X->X
        any point in X
        """
        X = Set()
        f = Function(binding_quantity=(X, X))
        x = Set(binding_quantity=(X, ), nested_depth=0)
        return f, x



class RelateUnderRelation(Property):
    """ Checks if elemnent1 Relation element2 """
    def __init__(self, relation_set, element1, element2):
        instance_check_and_exception_raise(relation_set, Set)
        self.relation_set = to_statement(relation_set)
        if len(unpack(relation_set).binding_quantity) != 2:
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
        if not unpack(element1).subset_of(binding[0]) or not unpack(element2).subset_of(binding[1]):
            raise Exception(f"Element 1 {element1} or element 2 {element2} don't lie in correct sets for relation")

    def __str__(self):
        return f"{self.element1} [{self.relation_set}] {self.element2}"

    def definition(self) -> Statement:
        """ xRy <=> (x, y) in R """
        return Statement(Relation.ELEMENTOF, to_statement(Set(binding_quantity=unpack(self.relation_set).binding_quantity, indexed_elements=(unpack(self.element1), unpack(self.element2)), quantor=Quantor.DEFINE)), self.relation_set)

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        any set (XxY)
        any element in X
        any element in Y
        """
        X, Y = Set(), Set()
        R = Set(binding_quantity=(X, Y))
        el1 = Set(binding_quantity=(X, ), nested_depth=0)
        el2 = Set(binding_quantity=(Y, ), nested_depth=0)
        return R, el1, el2

class DomainRelation(DefinitionGenerator):
    def __init__(self, relation_set):
        instance_check_and_exception_raise(relation_set, Set)
        self.relation_set = to_statement(relation_set)
        if len(unpack(relation_set).bindinding_quantity) != 2:
            raise Exception("Relation set is not a binary relation")

    def __str__(self):
        return f"dom({self.relation_set})"

    @cached_property
    def generate(self) -> Node:
        """ dom(R) = {x in X | exists y in Y: xRy} """
        binding = unpack(self.relation_set).binding_quantity
        y = Set(binding_quantity=(binding[1], ), nested_depth=0, quantor=Quantor.EXISTS)
        return ConditionedSet(binding[0], RelateUnderRelation(self.relation_set, Set(binding_quantity=(binding[0], ), quantor=Quantor.FORALL, nested_depth=0, association='#0'), y)).generate

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        any set (XxY)
        """
        return (Set(binding_quantity=(Set(), Set())), )

class CodomainRelation(DefinitionGenerator):
    def __init__(self, relation_set):
        instance_check_and_exception_raise(relation_set, Set)
        self.relation_set = to_statement(relation_set)
        if len(unpack(relation_set).bindinding_quantity) != 2:
            raise Exception("Relation set is not a binary relation")

    def __str__(self):
        return f"ran({self.relation_set})"

    @cached_property
    def generate(self) -> Node:
        """ ran(R) = {y in Y | exists x in X: xRy} """
        binding = unpack(self.relation_set).binding_quantity
        x = Set(binding_quantity=(binding[0], ), nested_depth=0, quantor=Quantor.EXISTS)
        return ConditionedSet(binding[1], RelateUnderRelation(self.relation_set, x, Set(binding_quantity=(binding[0], ), quantor=Quantor.FORALL, nested_depth=0, association='#0'))).generate

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        any set (XxY)
        """
        return (Set(binding_quantity=(Set(), Set())), )

class DiagonalRelation(DefinitionGenerator):
    def __init__(self, input_set):
        instance_check_and_exception_raise(input_set, Set)
        self.input_set = to_statement(input_set)

    def __str__(self):
        return rf"\Delta_{self.input_set}"

    @cached_property
    def generate(self) -> Node:
        """ Delta_X = {(x, x) | x in X} """
        X = unpack(self.input_set)
        diagonal_relation = Set(binding_quantity=(X, X))
        # y in \Delta_x <=> y[0] = y[1]
        y = Set(binding_quantity=(unpack(self.input_set), unpack(self.input_set)), quantor=Quantor.FORALL, nested_depth=0)
        NODE_DEFINITIONS[Node(diagonal_relation)] = Statement(LogicalOperation.BIIMPLICATION, Statement(Relation.ELEMENTOF, to_statement(y), to_statement(diagonal_relation)),
                  Statement(Relation.EQUAL, y[0], y[1]))
        return Node(diagonal_relation)

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        any set X
        """
        return (Set(), )


class InverseRelation(DefinitionGenerator):
    def __init__(self, relation_set):
        instance_check_and_exception_raise(relation_set, Set)
        self.relation_set = to_statement(relation_set)
        if len(unpack(relation_set).bindinding_quantity) != 2:
            raise Exception("Relation set is not a binary relation")

    def __str__(self):
        return f"{self.relation_set}^-1"

    @cached_property
    def generate(self) -> Node:
        """ R^-1 = {y in Y, x in X | xRy}"""
        unpacked: Set = unpack(self.relation_set)
        binding_set = replace(unpacked, binding_quantity=(unpacked.binding_quantity[1], unpacked.binding_quantity[0]))
        z = Set(binding_quantity=(unpacked.binding_quantity[0], unpacked.binding_quantity[1]), quantor=Quantor.FORALL, nested_depth=0)
        return ConditionedSet(binding_set, RelateUnderRelation(self.relation_set, z[0], z[1])).generate

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        any set (XxY)
        """
        return (Set(binding_quantity=(Set(), Set())), )

class ComposedRelation(DefinitionGenerator):
    def __init__(self, relation_set1, relation_set2):
        instance_check_and_exception_raise(relation_set1, Set)
        self.relation_set1 = to_statement(relation_set1)
        if len(unpack(relation_set1).binding_quantity) != 2:
            raise Exception("Relation set is not a binary relation")

        self.X = to_statement(unpack(relation_set1).binding_quantity[0])
        self.Y = to_statement(unpack(relation_set1).binding_quantity[1])

        instance_check_and_exception_raise(relation_set2, Set)
        self.relation_set2 = to_statement(relation_set2)
        if len(unpack(relation_set2).binding_quantity) != 2:
            raise Exception("Relation set is not a binary relation")

        if unpack(self.Y) != unpack(relation_set2).binding_quantity[0]:
            raise Exception("Composed relations domain and comdomain don't match up")
        self.Z = to_statement(unpack(relation_set2).binding_quantity[1])

    def __str__(self):
        return f'CompositionRelation({self.relation_set1}, {self.relation_set2})'

    @cached_property
    def generate(self) -> Node:
        """ S circ R = {(x, z) in X x Z | exsits y in Y: xRy and ySz} for R subsetq (X, Y), S subsetq (Y, Z) """
        xz = Set(binding_quantity=(unpack(self.X), unpack(self.Z)), quantor=Quantor.FORALL, association='#0', nested_depth=0)
        y = Set(binding_quantity=(unpack(self.Y)), quantor=Quantor.EXISTS, nested_depth=0)
        condition = Statement(LogicalOperation.AND, Statement(RelateUnderRelation(self.relation_set1, xz[0], y)), Statement(RelateUnderRelation(self.relation_set2, y, xz[1])))
        return ConditionedSet(Set(binding_quantity=(unpack(self.X), unpack(self.Z))), condition).generate

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        any set (XxY)
        any set (YxZ)
        """
        X, Y, Z = Set(), Set(), Set()
        R1 = Set(binding_quantity=(X, Y))
        R2 = Set(binding_quantity=(Y, Z))
        return R1, R2


class _RelationProperty(Property):
    def __init__(self, relation_set):
        instance_check_and_exception_raise(relation_set, Set)
        self.relation_set = to_statement(relation_set)
        if len(unpack(relation_set).binding_quantity) != 2:
            raise Exception("Relation set is not a binary relation")

        self.X = to_statement(unpack(relation_set).binding_quantity[0])
        self.Y = to_statement(unpack(relation_set).binding_quantity[1])

        if self.X != self.Y:
            raise Exception(f"Domain must be the same as codomain of relation")

    @abstractmethod
    def __str__(self):
        pass

    @abstractmethod
    def definition(self) -> Statement:
        pass

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        any set (XxX)
        """
        X = Set()
        return (Set(binding_quantity=(X, X)), )

class ReflexiveRelation(_RelationProperty):
    def __str__(self):
        return f'ReflexiveRelation({self.relation_set})'

    def definition(self) -> Statement:
        """ for all x in X: xRx """
        x = Set(binding_quantity=(unpack(self.X), ), quantor=Quantor.FORALL, nested_depth=0)
        return Statement(RelateUnderRelation(self.relation_set, x, x))


class IrreflexiveRelation(_RelationProperty):
    def __str__(self):
        return f'IrreflexiveRelation({self.relation_set})'

    def definition(self) -> Statement:
        """ for all x in X: xRx """
        x = Set(binding_quantity=(unpack(self.X), ), quantor=Quantor.FORALL, nested_depth=0)
        return RelateUnderRelation(self.relation_set, x, x).definition().negation


class SymmetricRelation(_RelationProperty):
    def __str__(self):
        return f"SymmetricRelation({self.relation_set})"

    def definition(self) -> Statement:
        """ for all x, y in X : xRy => yRx """
        x = Set(binding_quantity=(unpack(self.X), ), quantor=Quantor.FORALL, nested_depth=0)
        y = Set(binding_quantity=(unpack(self.X), ), quantor=Quantor.FORALL, nested_depth=0)
        return Statement(LogicalOperation.IMPLIES, Statement(RelateUnderRelation(self.relation_set, x, y)), Statement(RelateUnderRelation(self.relation_set, y, x)))


class AntisymmeticRelation(_RelationProperty):
    def __str__(self):
        return f"AntisymmetricRelation({self.relation_set})"

    def definition(self) -> Statement:
        """ for all x, y in X : xRy and yRx => x = y """
        x = Set(binding_quantity=(unpack(self.X), ), quantor=Quantor.FORALL, nested_depth=0)
        y = Set(binding_quantity=(unpack(self.X), ), quantor=Quantor.FORALL, nested_depth=0)
        lhs = Statement(LogicalOperation.AND, Statement(RelateUnderRelation(self.relation_set, x, y)), Statement(RelateUnderRelation(self.relation_set, y, x)))
        rhs = Statement(Relation.EQUAL, to_statement(x), to_statement(y))
        return Statement(LogicalOperation.IMPLIES, lhs, rhs)


class AsymmetricRelation(_RelationProperty):
    def __str__(self):
        return f"AsymmetricRelation({self.relation_set})"

    def definition(self) -> Statement:
        """ for all x, y in X : xRy => not yRx """
        x = Set(binding_quantity=(unpack(self.X),), quantor=Quantor.FORALL, nested_depth=0)
        y = Set(binding_quantity=(unpack(self.X),), quantor=Quantor.FORALL, nested_depth=0)
        return Statement(LogicalOperation.IMPLIES, Statement(RelateUnderRelation(self.relation_set, x, y)),
                         RelateUnderRelation(self.relation_set, y, x).definition().negation)


class TransitivRelation(_RelationProperty):
    def __str__(self):
        return f"SymmetricRelation({self.relation_set})"

    def definition(self) -> Statement:
        """ for all x, y, z in X : (xRy and yRz) => xRz """
        x = Set(binding_quantity=(unpack(self.X),), quantor=Quantor.FORALL, nested_depth=0)
        y = Set(binding_quantity=(unpack(self.X),), quantor=Quantor.FORALL, nested_depth=0)
        z = Set(binding_quantity=(unpack(self.X),), quantor=Quantor.FORALL, nested_depth=0)
        lhs = Statement(LogicalOperation.AND, Statement(RelateUnderRelation(self.relation_set, x, y)), Statement(RelateUnderRelation(self.relation_set, y, z)))
        return Statement(LogicalOperation.IMPLIES, lhs, Statement(RelateUnderRelation(self.relation_set, x, z)))


class EquivalenceRelation(_RelationProperty):
    def __str__(self):
        return f"EquivalenceRelation({self.relation_set})"

    def definition(self) -> Statement:
        """ Reflexiv, symmetric and transitiv """
        return build_and_combined_statement(ReflexiveRelation(self.relation_set), SymmetricRelation(self.relation_set), TransitivRelation(self.relation_set))


class EquivalenceClass(OperationDefinitionGenerator):
    def __init__(self, relation, element):
        """
        relation: either a relation set or EquivalenceRelation object
        element: an element x for that the equivalence class should be build
        """
        if not isinstance(relation, EquivalenceRelation):
            self.relation = EquivalenceRelation(relation)
        else:
            self.relation = relation

        instance_check_and_exception_raise(element, Set)
        self.element = to_statement(element)

        if not unpack(element).binding_quantity.subset_of(unpack(self.relation).binding_quantity[0]) or unpack(element).nested_depth != 0:
            raise Exception(f"{element} is not an element of the domain of {self.relation}")

    def __str__(self):
        return f'[{self.element}]_{self.relation}'

    @cached_property
    def operation(self) -> Function:
        try:
            return _OPERATION_DEFINITIONS[(type(self), unpack(self.relation))]
        except KeyError:
            res = Function(binding_quantity=(unpack(self.relation.X), ), association=f'[]_{self.relation}')
            _OPERATION_DEFINITIONS[(type(self), unpack(self.relation))] = res
            return res

    @cached_property
    def generate(self) -> Node:
        """ [x]_R = {y in X | xRy} :or: y in [x]_R <=> xRy """
        y = Set(binding_quantity=(unpack(self.relation.X), ), quantor=Quantor.FORALL, association='#0', nested_depth=0)
        return ConditionedSet(unpack(self.relation.X), Statement(RelateUnderRelation(self.relation.relation_set, self.element, y))).generate

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        any equivalence relation (XxX)
        any element in X
        """
        equiv_input = EquivalenceRelation.get_example_input()
        equiv_relation = EquivalenceRelation(*equiv_input)
        el = Set(binding_quantity=(unpack(equiv_relation.X), ))
        return *equiv_input, el


class QuotientSet(DefinitionGenerator):
    def __init__(self, relation):
        """
        relation: either equivalence set or EquivlanceRelation object
        """
        if not isinstance(relation, EquivalenceRelation):
            self.relation = EquivalenceRelation(relation)
        else:
            self.relation = relation

    def __str__(self):
        # Skipped on writting X / R, to avoid confusion
        return f'QuotinentSet({self.relation.X}, {self.relation})'

    @cached_property
    def generate(self) -> Node:
        """ X / R = {[x]_R | x in X} :or: y in X / R <=> exists x s.t. y in [x]_R """
        x = Set(binding_quantity=(unpack(self.relation.X), ), quantor=Quantor.EXISTS, nested_depth=0)
        y = Set(binding_quantity=(unpack(self.relation.X), ), quantor=Quantor.FORALL, nested_depth=0, association='#0')
        equiv_class_x = EquivalenceClass(self.relation, x).generate
        return ConditionedSet(unpack(self.relation.X).powerSet, Statement(Relation.ELEMENTOF, to_statement(y), to_statement(equiv_class_x))).generate

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        any equivalence Relation
        """
        return EquivalenceRelation.get_example_input()

class Preorder(_RelationProperty):
    def __str__(self):
        return f'Preorder({self.relation_set})'

    def definition(self) -> Statement:
        """ reflexiv and transitiv """
        return Statement(LogicalOperation.AND, Statement(ReflexiveRelation(self.relation_set)), Statement(TransitivRelation(self.relation_set)))


class PartialOrder(_RelationProperty):
    def __str__(self):
        return f'PartialOrder({self.relation_set})'

    def definition(self) -> Statement:
        """ reflexive and antisymmetric and transitiv """
        return build_and_combined_statement(ReflexiveRelation(self.relation_set), AntisymmeticRelation(self.relation_set), TransitivRelation(self.relation_set))


class TotalOrder(_RelationProperty):
    def __str__(self):
        return f'TotalOrder({self.relation_set})'

    def definition(self) -> Statement:
        """ ParialOrder & xRy or yRx"""
        x = Set(binding_quantity=(unpack(self.X), ), nested_depth=0, quantor=Quantor.FORALL)
        y = Set(binding_quantity=(unpack(self.X), ), nested_depth=0, quantor=Quantor.FORALL)
        strongly_connected = Statement(LogicalOperation.OR, Statement(RelateUnderRelation(self.relation_set, x, y)), Statement(RelateUnderRelation(self.relation_set, y, x)))
        return build_and_combined_statement(ReflexiveRelation(self.relation_set), AntisymmeticRelation(self.relation_set), TransitivRelation(self.relation_set), strongly_connected)


class StrictParialOrder(_RelationProperty):
    def __str__(self):
        return f'StrictPartialOrder({self.relation_set})'

    def definition(self) -> Statement:
        """ irreflexive and transitive """
        return Statement(LogicalOperation.AND, Statement(IrreflexiveRelation(self.relation_set)), Statement(TransitivRelation(self.relation_set)))


class SmallestElement(Property):
    def __init__(self, relation_set, input_set, element):
        """
        relation_set: either set or ParialOrder class
        """
        if not isinstance(relation_set, PartialOrder):
            self.relation = PartialOrder(relation_set)
        else:
            self.relation = relation_set

        instance_check_and_exception_raise(input_set, Set)
        self.input_set = to_statement(input_set)

        instance_check_and_exception_raise(element, Set)
        self.element = to_statement(element)

        if not unpack(input_set).subset_of(unpack(self.relation.X)) or unpack(input_set).nested_depth != 1:
            raise Exception(f'{input_set} is not a subset of the relations domain')

        if not unpack(element).subset_of(unpack(input_set)) or unpack(element).nested_depth != 0:
            raise Exception(f'{element} is not an element of the input set')

    def __str__(self):
        return f'SmallestElement({self.element} of {self.input_set} over {self.relation})'

    def definition(self) -> Statement:
        """ forall x in X: elementRx """
        return Statement(RelateUnderRelation(self.relation.relation_set, self.element, Set(binding_quantity=(unpack(self.relation.X), ), quantor=Quantor.FORALL, nested_depth=0)))

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        any parial order R subset of (XxX)
        any subset of X
        any element in subset
        """
        partial_order_input = PartialOrder.get_example_input()
        partial_order = PartialOrder(*partial_order_input)
        A = Set(binding_quantity=(partial_order.X.node_function.math_object, ))
        el = Set(binding_quantity=(A, ), nested_depth=0)
        return *partial_order_input, A, el

class LargestElement(Property):
    def __init__(self, relation_set, input_set, element):
        """
        relation_set: either set or ParialOrder class
        """
        if not isinstance(relation_set, PartialOrder):
            self.relation = PartialOrder(relation_set)
        else:
            self.relation = relation_set

        instance_check_and_exception_raise(input_set, Set)
        self.input_set = to_statement(input_set)

        instance_check_and_exception_raise(element, Set)
        self.element = to_statement(element)

        if not unpack(input_set).subset_of(unpack(self.relation.X)) or unpack(input_set).nested_depth != 1:
            raise Exception(f'{input_set} is not a subset of the relations domain')

        if not unpack(element).subset_of(unpack(input_set)) or unpack(element).nested_depth != 0:
            raise Exception(f'{element} is not an element of the input set')

    def __str__(self):
        return f'LargestElement({self.element} of {self.input_set} over {self.relation})'

    def definition(self) -> Statement:
        """ forall x in X: xRelement """
        return Statement(RelateUnderRelation(self.relation.relation_set, Set(binding_quantity=(unpack(self.relation.X),), quantor=Quantor.FORALL,
                                                 nested_depth=0), self.element))

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        any parial order R subset of (XxX)
        any subset of X
        any element in subset
        """
        partial_order_input = PartialOrder.get_example_input()
        partial_order = PartialOrder(*partial_order_input)
        A = Set(binding_quantity=(partial_order.X.node_function.math_object,))
        el = Set(binding_quantity=(A,), nested_depth=0)
        return *partial_order_input, A, el

class MinimalElement(Property):
    def __init__(self, relation_set, input_set, element):
        """
        relation_set: either set or ParialOrder class
        """
        if not isinstance(relation_set, PartialOrder):
            self.relation = PartialOrder(relation_set)
        else:
            self.relation = relation_set

        instance_check_and_exception_raise(input_set, Set)
        self.input_set = to_statement(input_set)

        instance_check_and_exception_raise(element, Set)
        self.element = to_statement(element)

        if not unpack(input_set).subset_of(unpack(self.relation.X)) or unpack(input_set).nested_depth != 1:
            raise Exception(f'{input_set} is not a subset of the relations domain')

        if not unpack(element).subset_of(unpack(input_set)) or unpack(element).nested_depth != 0:
            raise Exception(f'{element} is not an element of the input set')

    def __str__(self):
        return f'MinimalElement({self.element} of {self.input_set} over {self.relation})'

    def definition(self) -> Statement:
        """ forall x in X: x != element => not xRelement """
        x = Set(binding_quantity=(unpack(self.relation.X),), quantor=Quantor.FORALL, nested_depth=0)
        return Statement(LogicalOperation.IMPLIES, Statement(Relation.NEQUAL, to_statement(x), self.element),
                         RelateUnderRelation(self.relation.relation_set, x, self.element).definition().negation)

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        any parial order R subset of (XxX)
        any subset of X
        any element in subset
        """
        partial_order_input = PartialOrder.get_example_input()
        partial_order = PartialOrder(*partial_order_input)
        A = Set(binding_quantity=(partial_order.X.node_function.math_object,))
        el = Set(binding_quantity=(A,), nested_depth=0)
        return *partial_order_input, A, el

class MaximalElement(Property):
    def __init__(self, relation_set, input_set, element):
        """
        relation_set: either set or ParialOrder class
        """
        if not isinstance(relation_set, PartialOrder):
            self.relation = PartialOrder(relation_set)
        else:
            self.relation = relation_set

        instance_check_and_exception_raise(input_set, Set)
        self.input_set = to_statement(input_set)

        instance_check_and_exception_raise(element, Set)
        self.element = to_statement(element)

        if not unpack(input_set).subset_of(unpack(self.relation.X)) or unpack(input_set).nested_depth != 1:
            raise Exception(f'{input_set} is not a subset of the relations domain')

        if not unpack(element).subset_of(unpack(input_set)) or unpack(element).nested_depth != 0:
            raise Exception(f'{element} is not an element of the input set')

    def __str__(self):
        return f'MaximalElement({self.element} of {self.input_set} over {self.relation})'

    def definition(self) -> Statement:
        """ forall x in X: x != element => not elementRx """
        x = Set(binding_quantity=(unpack(self.relation.X),), quantor=Quantor.FORALL, nested_depth=0)
        return Statement(LogicalOperation.IMPLIES, Statement(Relation.NEQUAL, to_statement(x), self.element),
                         RelateUnderRelation(self.relation.relation_set, self.element, x).definition().negation)

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        any parial order R subset of (XxX)
        any subset of X
        any element in subset
        """
        partial_order_input = PartialOrder.get_example_input()
        partial_order = PartialOrder(*partial_order_input)
        A = Set(binding_quantity=(partial_order.X.node_function.math_object,))
        el = Set(binding_quantity=(A,), nested_depth=0)
        return *partial_order_input, A, el

class Wellorder(Property):
    def __init__(self, relation_set, input_set):
        """
        relation_set: either set or TotalOrder class
        """
        if not isinstance(relation_set, TotalOrder):
            self.relation = TotalOrder(relation_set)
        else:
            self.relation = relation_set

        instance_check_and_exception_raise(input_set, Set)
        self.input_set = to_statement(input_set)

        if not unpack(input_set).subset_of(unpack(self.relation.X)) or unpack(input_set).nested_depth != 1:
            raise Exception(f'{input_set} is not a subset of the relations domain')

    def __str__(self):
        return f'Wellorder({self.input_set} over {self.relation})'

    def definition(self) -> Statement:
        """ for all non-empty subset X => exists smallest element x """
        subset_X = Set(binding_quantity=(unpack(self.relation.X), ), quantor=Quantor.FORALL)
        x = Set(binding_quantity=(subset_X, ), quantor=Quantor.EXISTS, nested_depth=0)
        return Statement(LogicalOperation.IMPLIES,
                         Statement(NotEmptySet(subset_X)),
                         Statement(SmallestElement(self.relation.relation_set, subset_X, x)))

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        any total order R subset of (XxX)
        any subset of X
        """
        partial_order_input = PartialOrder.get_example_input()
        partial_order = PartialOrder(*partial_order_input)
        A = Set(binding_quantity=(partial_order.X.node_function.math_object,))
        return *partial_order_input, A


CLASS_TYPES: set[type] = {Graph, Identity, RestrictedFunction, Injective, Surjective, Bijective, LeftInverse, RightInverse, InverseFunction, Faser, Fixpoint, RelateUnderRelation, DomainRelation, CodomainRelation, DiagonalRelation, InverseRelation, ComposedRelation, ReflexiveRelation, IrreflexiveRelation, SymmetricRelation, AntisymmeticRelation, AsymmetricRelation, TransitivRelation, EquivalenceRelation, EquivalenceClass, QuotientSet, Preorder, PartialOrder, TotalOrder, StrictParialOrder, SmallestElement, LargestElement, MaximalElement, Wellorder}
PROPERTIES: set[type[Property]] = {t for t in CLASS_TYPES if issubclass(t, Property)}
GENERATORS: set[type[DefinitionGenerator]] = {t for t in CLASS_TYPES if issubclass(t, DefinitionGenerator)}
