from functools import cached_property
from typing import List, Tuple, Union, overload
from Statement import Statement, LogicalOperation, MetaObject, Bool, create_shadow_version, generate_ac_invariants, \
    OPERATION_PROPERTIES, OperationProperties, Relation
from MObject import Set, Quantor, Function, Object
from ExpressionTree import Node
from definitions.properties import Property, instance_of_type, instance_check_and_exception_raise, to_statement, \
    DefinitionGenerator, unpack, get_codomain, OperationDefinitionGenerator


class ConditionedSet(DefinitionGenerator):
    """ A conditioned set is a subset of a set given a sufficient boolean expression to decide if an element is included """
    def __init__(self, super_set, condition):
        instance_check_and_exception_raise(super_set, Set)
        self.super_set = to_statement(super_set)

        if not isinstance(condition, Statement):
            raise Exception(f"Given condition {condition} is not a sufficient boolean expression")
        if not isinstance(condition.node_function, LogicalOperation) or not isinstance(condition.node_function, Relation):
            raise Exception(f"Given condition {condition} is not a sufficient boolean expression")
        self.condition = condition
        # TODO: Check super_set is subset of condition's domain

    def __str__(self):
        return "{" + f"{self.condition}(element) | element in {self.super_set}" + "}"

    @cached_property
    def generate(self) -> Tuple[Object, Statement]:
        """ x in {x | x in super_set and condition(x)} <=> condition(x) """
        condition_set = Set()
        x = Set(binding_quantity=(self.super_set, ), quantor=Quantor.FORALL)

        # TODO: Implement Statement calls/Function applications
        statement = Statement(LogicalOperation.DOUBLEARROW,
                              Statement(Relation.ELEMENTOF, to_statement(x), to_statement(condition_set)),
                              Statement(self.condition(x)))

        return condition_set, statement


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
        return Statement(LogicalOperation.IMPLIES,
                         Statement(Relation.ELEMENTOF, x, self.set_a),
                         Statement(Relation.ELEMENTOF, x, self.set_b))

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
        return Statement(LogicalOperation.DOUBLEARROW,
                        Statement(Relation.ELEMENTOF, x, self.set_a),
                        Statement(Relation.ELEMENTOF, x, self.set_b))


class EmptySet(Property):
    def __init__(self, input_set):
        instance_check_and_exception_raise(input_set, Set)
        self.input_set = to_statement(input_set)

    def __str__(self):
        return f'{self.input_set} = ' + "{}"

    def definition(self) -> Statement:
        x = Node(Set(binding_quantity=(unpack(self.input_set), ), quantor=Quantor.FORALL, nested_depth=0))
        return Statement(Relation.NOTELEMENTOF, Statement(x), self.input_set)


class SetOperation(OperationDefinitionGenerator):
    """ Helper type class to generate set operations: Union, Intersection etc."""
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
        power_set = unpack(self.set_a).super_set.power_set
        return Function(binding_quantity=(Set(binding_quantity=(power_set, power_set)), power_set), association=self._symbol)

    @cached_property
    def generate(self) -> Tuple[Object, Statement]:
        return ConditionedSet(unpack(self.set_a).super_set, self._condition).generate


class SetUnion(SetOperation):
    def __init__(self, set_a, set_b):
        condition = Statement(LogicalOperation.OR,
                              Statement(Relation.ELEMENTOF, x, to_statement(set_a)),
                              Statement(Relation.ELEMENTOF, x, to_statement(set_b)))
        super().__init__(set_a, set_b, '∪', condition)

class SetIntersection(SetOperation):
    def __init__(self, set_a, set_b):
        condition = Statement(LogicalOperation.OR,
                              Statement(Relation.ELEMENTOF, x, to_statement(set_a)),
                              Statement(Relation.ELEMENTOF, x, to_statement(set_b)))
        super().__init__(set_a, set_b, '∩', condition)


class SetDifference(SetOperation):
    def __init__(self, set_a, set_b):
        condition = Statement(LogicalOperation.AND,
                              Statement(Relation.ELEMENTOF, x, to_statement(set_a)),
                              Statement(Relation.NOTELEMENTOF, x, to_statement(set_b)))
        super().__init__(set_a, set_b, '\\', condition)


class SetSymmetricDifference(SetOperation):
    def __init__(self, set_a, set_b):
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
        return Function(binding_quantity=(Set(binding_quantity=(power_set, power_set)), power_set), association='C')

    @cached_property
    def generate(self) -> Tuple[Object, Statement]:
        return SetDifference(self.super_set, self.input_set).generate


class SetFamily(DefinitionGenerator):
    """ The image of a generator_function over an index set """
    def __init__(self, index_set, generator_function):
        instance_check_and_exception_raise(index_set, Set)
        self.index_set = to_statement(Set)

        instance_check_and_exception_raise(generator_function, Function)
        self.generator_function = to_statement(generator_function)
        # Here we know that the generator_function's node object must be a node
        if not self.generator_function.node_function.node_object.domain == unpack(index_set):
            raise Exception(f"Generator function does not take index set as input")

    def __str__(self):
        return f"{self.generator_function}({self.index_set})"

    def __getitem__(self, index):
        # TODO: Check if item is an instance of the index set
        return self.generator_function(index)

    @cached_property
    def generate(self) -> Tuple[Object, Statement]:
        """ generator_function(index_set) """
        return self.generator_function(self.index_set)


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
            self.index_set = x.index_set
            self.generator_function = x.generator_function

        instance_check_and_exception_raise(x, Set)
        self.index_set = to_statement(Set)

        instance_check_and_exception_raise(y, Function)
        self.generator_function = to_statement(y)
        # Here we know that the generator_function's node object must be a node
        if not self.generator_function.node_function.node_object.domain == unpack(x):
            raise Exception(f"Generator function does not take index set as input")

    def __str__(self):
        return "U_{" + f"i \in {self.index_set}" + "}(" + f"{self.generator_function}(i))"

    @cached_property
    def generate(self) -> Tuple[Object, Statement]:
        """ {x | exists i in index_set: x in generator_function(i)} """
        # TODO: From codomain don't use powerset but element of powerset
        return ConditionedSet(get_codomain(self.generator_function),
                              Statement(Relation.ELEMENTOF, x,
                                                        self.generator_function(Set(binding_quantity=(self.index_set, ), quantor=Quantor.EXISTS, nested_depth=0)))
                              ).generate


class SetFamilyIntersection(DefinitionGenerator):
    """ The set of elements that are included in all sets of SetFamily """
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
            self.index_set = x.index_set
            self.generator_function = x.generator_function

        instance_check_and_exception_raise(x, Set)
        self.index_set = to_statement(Set)

        instance_check_and_exception_raise(y, Function)
        self.generator_function = to_statement(y)
        # Here we know that the generator_function's node object must be a node
        if not self.generator_function.node_function.node_object.domain == unpack(x):
            raise Exception(f"Generator function does not take index set as input")

    def __str__(self):
        return "∩_{" + f"i \in {self.index_set}" + "}(" + f"{self.generator_function}(i))"

    @cached_property
    def generate(self) -> Tuple[Object, Statement]:
        """ {x | forall i in index_set: x in generator_function(i)} """
        # TODO: From codomain don't use powerset but element of powerset
        return ConditionedSet(get_codomain(self.generator_function),
                              Statement(Relation.ELEMENTOF, x,
                                                        self.generator_function(Set(binding_quantity=(self.index_set, ), quantor=Quantor.FORALL, nested_depth=0)))
                              ).generate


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
        x = Statement(Node(Set(binding_quantity=(self.A, ), quantor=Quantor.FORALL)))
        return Statement(LogicalOperation.IMPLIES,
                         Statement(Relation.ELEMENTOF, x, self.A),
                         Statement(Relation.NOTELEMENTOF, x, self.B))


class Partition(Property):
    """ A non-empty family of sets that are pairwise disjunkt of the input set, such that the union is X """
    @overload
    def __init__(self, input_set, x: SetFamily) -> None: ...
    @overload
    def __init__(self, input_set, x, y) -> None: ...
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

        self.set_family = SetFamily(x, y)

    def __str__(self):
        return f"Partion of {self.input_set}"

    def definition(self) -> Statement:
        non_empty = EmptySet(self.input_set).definition().negation

        i, j = Set(binding_quantity=(unpack(self.set_family.index_set), ), quantor=Quantor.FORALL, nested_depth=0), Set(binding_quantity=(unpack(self.set_family.index_set), ), quantor=Quantor.FORALL, nested_depth=0)
        pairwise_disjunct = Statement(LogicalOperation.IMPLIES,
                                      Statement(Relation.NEQUAL, to_statement(i), to_statement(j)),
                                      Disjunct(self.set_family[i], self.set_family[j]).definition())

        partition_union_set, partion_union_defintion = SetFamilyUnion(self.set_family).generate
        union_equals_input_set = Statement(Relation.EQUAL, to_statement(partition_union_set), self.input_set)

        # Non-empty and pairwise_disjunct and union_equals_input_set and union_definition
        return Statement(LogicalOperation.AND,
                         Statement(LogicalOperation.AND,
                                   non_empty, pairwise_disjunct),
                         Statement(LogicalOperation.AND,
                                   union_equals_input_set, partion_union_defintion
                         ))


class PreimageSet(DefinitionGenerator):
    """ The preimeage set of a function is the set of elements in the domain that when mapped by f lie in the input_set"""
    def __init__(self, input_set, function):
        instance_check_and_exception_raise(function, Function)
        self.function = to_statement(function)

        instance_check_and_exception_raise(input_set, Set)
        self.input_set = to_statement(input_set)
        if not self.input_set.node_function.node_object.binding_quantity.subset_of(self.function.node_function.node_object.codomain):
            raise f"{self.input_set} is not a subset of the functions codomain {self.function.node_function.node_object.codomain}"

    def __str__(self):
        return f"{self.function}^-1({self.input_set})"

    @cached_property
    def generate(self) -> Tuple[Object, Statement]:
        """ x in f^-1(A) <=> exists y in A: f(x) = y """
        output_set = self.function.node_function.node_object.codomain
        # TODO: Create object y
        condition = Statement(Relation.EQUAL, self.function(x), Statement(Node(Set(binding_quantity=(output_set,), quantor=Quantor.EXISTS, nested_depth=0))))
        return ConditionedSet(self.input_set, condition).generate