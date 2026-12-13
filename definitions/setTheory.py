from functools import cached_property
from typing import Tuple, overload, Dict, Union
from Statement import Statement, LogicalOperation, Relation, Property, MetaObject
from MObject import Set, Quantor, Function, Object
from ExpressionTree import Node
from definitions.properties import instance_check_and_exception_raise, to_statement, \
    DefinitionGenerator, unpack, get_codomain, OperationDefinitionGenerator, get_domain, reduce, \
    NODE_DEFINITIONS


class ConditionedSet(DefinitionGenerator):
    """ A conditioned set is a subset of a set given a sufficient boolean expression to decide if an element is included """
    def __init__(self, super_set, condition, output_set = None):
        instance_check_and_exception_raise(super_set, Set)
        self.super_set = to_statement(super_set)

        if isinstance(condition, Statement):
            if not isinstance(condition.node_function, LogicalOperation) and not isinstance(condition.node_function, Relation):
                breakpoint()
                raise Exception(f"Given condition {condition} is not a sufficient boolean expression")
            self.condition = condition
        elif isinstance(condition, Property):
            self.condition = Statement(condition)
        else:
            raise Exception(f"Given condition {condition} is not a sufficient boolean expression")

        if not output_set:
            condition_set = Set(binding_quantity=(unpack(super_set), ))
            self.output_set = condition_set
        else:
            self.output_set = output_set
            if not isinstance(self.output_set, Node):
                self.output_set = Node(unpack(output_set))

        # TODO: Check super_set is subset of condition's domain

    def __str__(self):
        return "{" + f"{self.condition}(element) | element in {self.super_set}" + "}"

    @cached_property
    def generate(self) -> Node:
        """ x in {x | x in super_set and condition(x)} <=> condition(x) """
        x = Set(binding_quantity=(unpack(self.super_set), ), quantor=Quantor.FORALL, nested_depth=0)
        # TODO: Implement Statement calls/Function applications
        statement = Statement(LogicalOperation.BIIMPLICATION,
                              Statement(Relation.ELEMENTOF, to_statement(x), to_statement(self.output_set)),
                              self.condition(x))

        NODE_DEFINITIONS[self.output_set] = statement
        return self.output_set

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        any set
        any condition
        """
        # TODO: Fix that MetaObject binding
        return Set(), MetaObject(Statement)


class SingleElementSet(DefinitionGenerator):
    """ A set only contataing one given element """
    def __init__(self, element):
        instance_check_and_exception_raise(element, Set)
        self.element = to_statement(element)

    def __str__(self):
        return "{" + str(self.element) + "}"

    @cached_property
    def generate(self) -> Node:
        """ y in {x} <=> y = x """
        y = Set(binding_quantity=unpack(self.element).binding_quantity, quantor=Quantor.FORALL, association='#0')
        return ConditionedSet(unpack(self.element).powerSet, Statement(Relation.EQUAL, to_statement(y), self.element)).generate

    @classmethod
    def get_example_input(cls) -> Tuple:
        """
        any element
        """
        return (Set(binding_quantity=(Set(), )), )


class Subsetq(Property):
    def __init__(self, set_a, set_b):
        instance_check_and_exception_raise(set_a, Set)
        self.set_a = to_statement(set_a)

        instance_check_and_exception_raise(set_b, Set)
        self.set_b = to_statement(set_b)

    def __str__(self):
        return f'{self.set_a}⊆{self.set_b}'

    def definition(self) -> Statement:
        """ x in A => x in B """
        x = Set(binding_quantity=(unpack(self.set_a), ), quantor=Quantor.FORALL, association='#0')
        return Statement(LogicalOperation.IMPLIES,
                         Statement(Relation.ELEMENTOF, to_statement(x), self.set_a),
                         Statement(Relation.ELEMENTOF, to_statement(x), self.set_b))

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        any set A
        any set B
        """
        return Set(), Set()

class SetEqual(Property):
    def __init__(self, set_a, set_b):
        instance_check_and_exception_raise(set_a, Set)
        self.set_a = to_statement(set_a)

        instance_check_and_exception_raise(set_b, Set)
        self.set_b = to_statement(set_b)

    def __str__(self):
        return f'{self.set_a} = {self.set_b}'

    def definition(self) -> Statement:
        """ x in A <=> x in B """
        x = to_statement(Set(binding_quantity=(unpack(self.set_a),), quantor=Quantor.FORALL, association='#0'))
        return Statement(LogicalOperation.BIIMPLICATION,
                        Statement(Relation.ELEMENTOF, x, self.set_a),
                        Statement(Relation.ELEMENTOF, x, self.set_b))

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        any set A
        any set B
        """
        return Set(), Set()


class EmptySet(DefinitionGenerator):
    def __init__(self):
        pass

    def __str__(self):
        return "{}"

    @cached_property
    def generate(self) -> Node:
        """ for all x in empty_set : x not in empty_set"""
        empty_set = Set(association='{}')
        x = Set(binding_quantity=(empty_set,), quantor=Quantor.FORALL, nested_depth=0)

        res = Node(empty_set)
        NODE_DEFINITIONS[res] = Statement(Relation.NOTELEMENTOF, to_statement(x), to_statement(empty_set))
        return res

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        return ()


class NotEmptySet(Property):
    def __init__(self, input_set):
        instance_check_and_exception_raise(input_set, Set)
        self.input_set = to_statement(input_set)

    def __str__(self):
        return f"{self.input_set} != " + "{}"

    def definition(self) -> Statement:
        """ exists x in X : x in X"""
        return Statement(Relation.ELEMENTOF, to_statement(Set(binding_quantity=(unpack(self.input_set), ), quantor=Quantor.EXISTS, nested_depth=0)), self.input_set)

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        any set
        """
        return (Set(), )

class _SetOperation(OperationDefinitionGenerator):
    """ Helper type class to generate set operations: Union, Intersection, etc."""
    def __init__(self, set_a, set_b, symbol: str, condition: Statement):
        instance_check_and_exception_raise(set_a, Set)
        self.set_a = to_statement(set_a)

        instance_check_and_exception_raise(set_b, Set)
        self.set_b = to_statement(set_b)

        self._symbol = symbol
        self._condition = condition

    def __str__(self):
        return f'{self.set_a} {self._symbol} {self.set_b}'

    @cached_property
    def operation(self) -> Function:
        power_set_a = unpack(self.set_a).super_set.powerSet
        power_set_b = unpack(self.set_b).super_set.powerSet
        try:
            return _OPERATION_DEFINITIONS[(type(self), (power_set_a, power_set_b))]
        except KeyError:
            res = Function(binding_quantity=(Set(binding_quantity=(power_set_a, power_set_b)), power_set_a), association=self._symbol)
            _OPERATION_DEFINITIONS[(type(self), (power_set_a, power_set_b))] = res
            return res

    @cached_property
    def generate(self) -> Node:
        """ Returns the set operation(A, B) and the according defining condition """
        try:
            application = Node(self.operation).insert_argument(unpack(self.set_a), unpack(self.set_b))
        except Exception:
            breakpoint()

        # Write condition into application
        _ = ConditionedSet(unpack(self.set_a).super_set, self._condition, application).generate
        return application

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        any set A
        any set B
        """
        return Set(), Set()


class SetUnion(_SetOperation):
    def __init__(self, set_a, set_b):
        x = to_statement(Set(binding_quantity=(unpack(set_a), ), quantor=Quantor.FORALL, association='#0'))
        condition = Statement(LogicalOperation.OR,
                              Statement(Relation.ELEMENTOF, x, to_statement(set_a)),
                              Statement(Relation.ELEMENTOF, x, to_statement(set_b)))
        super().__init__(set_a, set_b, '∪', condition)

class SetIntersection(_SetOperation):
    def __init__(self, set_a, set_b):
        x = to_statement(Set(binding_quantity=(unpack(set_a),), quantor=Quantor.FORALL, association='#0'))
        condition = Statement(LogicalOperation.OR,
                              Statement(Relation.ELEMENTOF, x, to_statement(set_a)),
                              Statement(Relation.ELEMENTOF, x, to_statement(set_b)))
        super().__init__(set_a, set_b, '∩', condition)


class SetDifference(_SetOperation):
    def __init__(self, set_a, set_b):
        x = to_statement(Set(binding_quantity=(unpack(set_a),), quantor=Quantor.FORALL, association='#0'))
        condition = Statement(LogicalOperation.AND,
                              Statement(Relation.ELEMENTOF, x, to_statement(set_a)),
                              Statement(Relation.NOTELEMENTOF, x, to_statement(set_b)))
        super().__init__(set_a, set_b, '\\', condition)


class SetSymmetricDifference(_SetOperation):
    def __init__(self, set_a, set_b):
        x = to_statement(Set(binding_quantity=(unpack(set_a),), quantor=Quantor.FORALL, association='#0'))
        condition = Statement(LogicalOperation.OR,
                              Statement(Relation.ELEMENTOF, x, to_statement(set_a)),
                              Statement(Relation.ELEMENTOF, x, to_statement(set_b)))
        super().__init__(set_a, set_b, '△', condition)


class SetCompliment(OperationDefinitionGenerator):
    """ The compliment of a set regarding a super_set is the difference of the super_set to the set"""
    def __init__(self, input_set, super_set):
        instance_check_and_exception_raise(input_set, Set)
        self.input_set = to_statement(input_set)

        instance_check_and_exception_raise(super_set, Set)
        self.super_set = to_statement(super_set)
        if not unpack(input_set).subset_of(unpack(super_set)):
            raise Exception(f"Input set {input_set} must be subset of {super_set}")

    def __str__(self):
        return f'{self.input_set}^C'

    @cached_property
    def operation(self) -> Function:
        power_set = unpack(self.super_set).power_set
        try:
            return _OPERATION_DEFINITIONS[(type(self), power_set)]
        except KeyError:
            res = Function(binding_quantity=(Set(binding_quantity=(power_set, power_set)), power_set), association='C')
            _OPERATION_DEFINITIONS[(type(self), power_set)] = res
            return res
        
    @cached_property
    def generate(self) -> Node:
        return SetDifference(self.super_set, self.input_set).generate

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        any set A
        any superset of A
        """
        super_set = Set()
        A = Set(binding_quantity=(super_set, ))
        return A, super_set


class SetFamily(OperationDefinitionGenerator):
    """ The image of a generator_function over an index set """
    def __init__(self, index_set, generator_function):
        instance_check_and_exception_raise(index_set, Set)
        self.index_set = to_statement(index_set)

        instance_check_and_exception_raise(generator_function, Function)
        self.generator_function = to_statement(generator_function)
        # Here we know that the generator_function's node object must be a function
        if not self.generator_function.node_function.node_object.domain == unpack(index_set):
            raise Exception(f"Generator function does not take index set as input")

    def __str__(self):
        return f"{self.generator_function}({self.index_set})"

    def __getitem__(self, index):
        # TODO: Check if item is an instance of the index set
        index_unpacked = unpack(index)
        if not isinstance(index_unpacked, Set) or not index_unpacked.variable or not index_unpacked.subset_of(unpack(self.index_set)):
            raise Exception(f"Index {index} is not in index set {self.index_set}")
        return self.generator_function.insert_argument(index)

    @cached_property
    def operation(self) -> Function:
        return Function(binding_quantity=(get_domain(self.generator_function), get_codomain(self.generator_function)), association='SetFamily')

    @cached_property
    def generate(self) -> Node:
        # TODO: Needs fixing all of set families
        """ generator_function(index_set) """
        application = Node(self.operation).insert_argument(self.index_set)
        return application

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        any index set
        any function from that index set to another power set
        """
        index_set = Set()
        X = Set()
        f = Function(binding_quantity=(index_set, X.powerSet))
        return index_set, f


class SetFamilyUnion(DefinitionGenerator):
    """ The union of all sets in a SetFamily """
    @overload
    def __init__(self, x: SetFamily) -> None: ...
    @overload
    def __init__(self, x, y) -> None: ...
    def __init__(self, x, y=None):
        """
        x: Either an instance of a SetFamily or an index set
        y: Either none or a generator function
        """
        if y is None:
            if not isinstance(x, SetFamily):
                raise Exception("Expected either a SetFamily or an index set and gnerator function")
            self.set_family = x
        else:
            self.set_family = SetFamily(x, y)

    def __repr__(self):
        return "U_{" + f"i in {self.set_family.index_set}" + "}(" + f"{self.set_family.generator_function}(i))"

    def __str__(self):
        return "U_{" + f"i in {self.set_family.index_set}" + "}(" + f"{self.set_family.generator_function}(i))"

    @cached_property
    def generate(self) -> Node:
        """ {x | exists i in index_set: x in generator_function(i)} """
        x = to_statement(Set(binding_quantity=(get_codomain(self.set_family.generator_function), ), quantor=Quantor.FORALL, association='#0'))
        return ConditionedSet(get_codomain(self.set_family.generator_function),
                              Statement(Relation.ELEMENTOF, x,
                                                        Statement(self.set_family.generator_function.node_function.insert_argument(Set(binding_quantity=(unpack(self.set_family.index_set), ), quantor=Quantor.EXISTS, nested_depth=0))))
                              ).generate

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        return SetFamily.get_example_input()


class SetFamilyIntersection(DefinitionGenerator):
    """ The set of elements that are included in all sets of SetFamily """
    @overload
    def __init__(self, x: SetFamily) -> None:
        ...
    @overload
    def __init__(self, x, y) -> None:
        ...
    def __init__(self, x, y=None):
        """
        x: Either an instance of a SetFamily or an index set
        y: Either none or a generator function
        """
        if y is None:
            if not isinstance(x, SetFamily):
                raise Exception("Expected either a SetFamily or an index set and gnerator function")
            self.set_family = x
        else:
            self.set_family = SetFamily(x, y)

    def __str__(self):
        return "∩_{" + f"i in {self.set_family.index_set}" + "}(" + f"{self.set_family.generator_function}(i))"

    @cached_property
    def generate(self) -> Node:
        """ {x | forall i in index_set: x in generator_function(i)} """
        x = to_statement(
            Set(binding_quantity=(get_codomain(self.set_family.generator_function),), quantor=Quantor.FORALL,
                association='#0'))
        return ConditionedSet(get_codomain(self.set_family.generator_function),
                              Statement(Relation.ELEMENTOF, x,
                                        Statement(self.set_family.generator_function.node_function.insert_argument(
                                            Set(binding_quantity=(unpack(self.set_family.index_set),), quantor=Quantor.FORALL,
                                                nested_depth=0))))
                              ).generate

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        return SetFamily.get_example_input()

class Disjunct(Property):
    def __init__(self, setA, setB):
        instance_check_and_exception_raise(setA, Set)
        self.A = to_statement(setA)
        instance_check_and_exception_raise(setB, Set)
        self.B = to_statement(setB)

    def __str__(self):
        return f"{self.A} ∩ {self.B} = {'{}'}"

    def definition(self) -> Statement:
        """ disjucnt(A, B) <=> x in A => x not in B """
        x = Statement(Node(Set(binding_quantity=(unpack(self.A), ), quantor=Quantor.FORALL)))
        return Statement(LogicalOperation.IMPLIES,
                         Statement(Relation.ELEMENTOF, x, self.A),
                         Statement(Relation.NOTELEMENTOF, x, self.B))

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        any set A
        any set B
        """
        return Set(), Set()


class Partition(Property):
    """ A non-empty family of sets that are pairwise disjunkt of the input set such that the union is X """
    def __init__(self, input_set, x, y=None):
        """
        input_set: the set that the family is a partition of
        x: either an instance of a SetFamily or an index set
        y: None or a generator function
        """
        instance_check_and_exception_raise(input_set, Set)
        self.input_set = to_statement(input_set)

        if y is None:
            if not isinstance(x, SetFamily):
                raise Exception("Expected either a SetFamily or index set and generator function")
            self.set_family = x
        else:
            self.set_family = SetFamily(x, y)

    def __str__(self):
        return f"Partion of {self.input_set}"

    def definition(self) -> Statement:
        non_empty = Statement(Relation.NEQUAL, self.set_family.generator_function.insert_argument(Set(binding_quantity=(get_domain(self.set_family.generator_function), ), nested_depth=0, quantor=Quantor.FORALL)), Statement(EmptySet().generate))


        i, j = Set(binding_quantity=(unpack(self.set_family.index_set), ), quantor=Quantor.FORALL, nested_depth=0), Set(binding_quantity=(unpack(self.set_family.index_set), ), quantor=Quantor.FORALL, nested_depth=0)
        pairwise_disjunct = Statement(LogicalOperation.IMPLIES,
                                      Statement(Relation.NEQUAL, to_statement(i), to_statement(j)),
                                      Disjunct(self.set_family[i], self.set_family[j]).definition())

        partition_union_set = SetFamilyUnion(self.set_family).generate
        union_equals_input_set = Statement(Relation.EQUAL, to_statement(partition_union_set), self.input_set)

        # Non-empty and pairwise_disjunct and union_equals_input_set and union_definition
        return Statement(LogicalOperation.AND,
                         Statement(LogicalOperation.AND,
                                   non_empty, pairwise_disjunct),
                         union_equals_input_set)

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        any set X
        any set family of P(X)
        """
        set_family_input = SetFamily.get_example_input()
        set_family = SetFamily(*set_family_input)
        X = set_family.generator_function.node_function.math_object.codomain
        return X, *set_family_input

class PreimageSet(OperationDefinitionGenerator):
    """ The preimeage set of a function is the set of elements in the domain that when mapped by f lie in the input_set"""
    def __init__(self, input_set, function):
        instance_check_and_exception_raise(function, Function)
        self.function = to_statement(function)

        instance_check_and_exception_raise(input_set, Set)
        self.input_set = to_statement(input_set)
        if not unpack(self.input_set).subset_of(unpack(function).codomain):
            raise Exception(f"{self.input_set} is not a subset of the functions codomain {self.function.node_function.node_object.codomain}")

    def __str__(self):
        return f"{self.function}^-1({self.input_set})"

    @cached_property
    def operation(self) -> Function:
        """ Returns the 'preimiage' operation """
        s1_binding = (unpack(self.input_set).super_set, get_codomain(self.function))
        binding = (s1_binding, get_domain(self.function))
        try:
            return _OPERATION_DEFINITIONS[(type(self), binding)]
        except KeyError:
            preimage_function = Function(binding_quantity=(Set(binding_quantity=s1_binding), get_domain(self.function)), association='preimage', desired_input_types=(Set, Function))
            _OPERATION_DEFINITIONS[(type(self), binding)] = preimage_function
            return preimage_function

    @cached_property
    def generate(self) -> Node:
        """ x in f^-1(A) <=> f(x) in A """
        x = Set(binding_quantity=(get_domain(self.function),), quantor=Quantor.FORALL, association='#0', nested_depth=0)

        res = Node(self.operation).insert_argument(unpack(self.input_set), reduce(self.function))

        condition = Statement(Relation.ELEMENTOF, Statement(self.function.node_function.insert_argument(x)), self.input_set)
        # Write condition into set
        _ = ConditionedSet(get_domain(self.function), condition, res).generate
        return res

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        any set Y
        any set function X->Y
        """
        X, Y = Set(), Set()
        f = Function(binding_quantity=(X, Y))
        input_set = Set(binding_quantity=(Y, ))
        return input_set, f


_OPERATION_DEFINITIONS: Dict[Tuple[type, Tuple[Set, ...]], Function] = {}
CLASS_TYPES: set[type] = {ConditionedSet, SingleElementSet, Subsetq, SetEqual, EmptySet, NotEmptySet, SetUnion, SetIntersection, SetDifference, SetSymmetricDifference, SetCompliment, SetFamily, SetFamilyUnion, SetFamilyIntersection, Disjunct, Partition, PreimageSet}
PROPERTIES: set[type[Property]] = {t for t in CLASS_TYPES if issubclass(t, Property)}
GENERATORS: set[type[DefinitionGenerator]] = {t for t in CLASS_TYPES if issubclass(t, DefinitionGenerator)}