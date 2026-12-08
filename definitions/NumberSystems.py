from functools import cached_property
from typing import Tuple, overload, Dict
from Statement import Statement, LogicalOperation, Relation, MetaObject
from MObject import Set, Quantor, Function, Object
from ExpressionTree import Node
from definitions.functions import QuotientSet
from definitions.properties import Property, instance_check_and_exception_raise, to_statement, \
    DefinitionGenerator, unpack, get_codomain, OperationDefinitionGenerator, FunctionDefinitionGenerator, \
    NODE_DEFINITIONS, reduce
from definitions.setTheory import SingleElementSet, Subsetq, EmptySet, NotEmptySet, SetUnion, ConditionedSet


class InductiveSet(Property):
    def __init__(self, input_set):
        instance_check_and_exception_raise(input_set, Set)
        self.input_set = to_statement(input_set)

    def __str__(self):
        return f"InductiveSet({self.input_set})"

    def definition(self) -> Statement:
        """ for all x in I: x U {x} in I """
        x = Set(binding_quantity=(unpack(self.input_set), ), quantor=Quantor.FORALL, nested_depth=0)
        x_set = SingleElementSet(x).generate
        return Statement(Relation.EQUAL, to_statement(x), to_statement(x_set))


class NaturalNumbers(DefinitionGenerator):
    """ We define the natural numbers as the smallest inductive set """
    def __init__(self):
        pass

    def __str__(self):
        return "ℕ"

    @cached_property
    def generate(self) -> Node:
        """ Inductive(N) and Inductive(J) => N subsetq J """
        try:
            return _GENERATOR_OBJECTS[(type(self), ())]
        except KeyError:
            natural_numbers = Set(association='ℕ')
            J = Set()
            NODE_DEFINITIONS[Node(natural_numbers)] = Statement(LogicalOperation.AND, Statement(InductiveSet(natural_numbers)), Statement(LogicalOperation.IMPLIES, Statement(InductiveSet(J)), Statement(Subsetq(natural_numbers, J))))
            _GENERATOR_OBJECTS[(type(self), ())] = Node(natural_numbers)
            return Node(natural_numbers)

class Zero(DefinitionGenerator):
    """ 0:=emtpy_set """
    def __init__(self):
        pass

    def __str__(self):
        return '0'

    @cached_property
    def generate(self) -> Node:
        try:
            return _GENERATOR_OBJECTS[(type(self), ())]
        except KeyError:
            zero = Set(binding_quantity=(unpack(NaturalNumbers().generate), ), nested_depth=0, association='0')
            _GENERATOR_OBJECTS[(type(self), ())] = Node(zero)
            return Node(zero)


def _in_natural_numbers(k):
    if not unpack(k).variable or not unpack(k).subset_of(unpack(NaturalNumbers().generate)):
        raise Exception(f"{k} is not a positive integer")


class SuccessorFunction(OperationDefinitionGenerator):
    def __init__(self, number):
        instance_check_and_exception_raise(number, Set)
        self.number = to_statement(number)

        _in_natural_numbers(unpack(number))

    def __str__(self):
        return f'Successor'

    @cached_property
    def operation(self) -> Function:
        try:
            return _OPERATION_DEFINITIONS[(type(self), ())]
        except KeyError:
            S = Function(binding_quantity=(unpack(NaturalNumbers().generate), unpack(NaturalNumbers().generate)), association='Succesor')
            _OPERATION_DEFINITIONS[(type(self), ())] = S
            return S

    @cached_property
    def generate(self) -> Node:
        return Node(self.operation).insert_argument(reduce(self.number))

    @cached_property
    def generator_definition(self) -> Statement:
        """ S(n) = n U {n} """
        succ_set = SingleElementSet(self.number).generate
        succ = SetUnion(self.number, succ_set).generate

        return Statement(succ)


# TODO: Implement peano-strucutre?

class _OperationNat(DefinitionGenerator):
    def __init__(self, a, b, symbol: str):
        instance_check_and_exception_raise(a, Set)
        self.a = to_statement(a)

        instance_check_and_exception_raise(b, Set)
        self.b = to_statement(b)

        _in_natural_numbers(a)
        _in_natural_numbers(b)

        self._symbol = symbol

    def __str__(self):
        return self._symbol

    @cached_property
    def operation(self) -> Function:
        try:
            return _OPERATION_DEFINITIONS[(type(self), ())]
        except KeyError:
            nat: Set = unpack(NaturalNumbers().generate)
            op_nat = Function(binding_quantity=(Set(binding_quantity=(nat, nat)), nat), association=self._symbol)           # Here goes the definition of that operation
            # Here goes the definition of that operation
            # a + b := S^b(a)
            # TODO: Implement reccursive structure here with edge weigth
            # definition = Statement(MetaObject(Statement))
            # NODE_DEFINITIONS[self.generate] = definition

            _OPERATION_DEFINITIONS[(type(self), ())] = op_nat
            return op_nat

    @cached_property
    def generate(self) -> Node:
        return Node(self.operation).insert_argument(reduce(self.a), reduce(self.b))


class AddNat(_OperationNat):
    def __init__(self, a, b):
        super().__init__(a, b, '+_N')


class SubNat(_OperationNat):
    def __init__(self, a, b):
        super().__init__(a, b, '-_N')


class MultiplyNat(_OperationNat):
    def __init__(self, a, b):
        super().__init__(a, b, '⋅_N')


# TODO: Maybe put this to be an order?
class NatLeq(Property):
    """ Define n <= m """
    def __init__(self, natural_numbers, n, m):
        if not isinstance(natural_numbers, NaturalNumbers):
            raise Exception(f"Natural numbers must be of instanstance Natural numbers")
        self.nat = natural_numbers

        instance_check_and_exception_raise(n, Set)
        self.n = n
        _in_natural_numbers(n, natural_numbers)

        instance_check_and_exception_raise(m, Set)
        self.m = m
        _in_natural_numbers(m, natural_numbers)

    def __str__(self):
        return f"{self.n}<={self.m}"

    def definition(self) -> Statement:
        """ n <= m <=> n subsetq m """
        return Subsetq(self.n, self.m).definition()


class Integers(DefinitionGenerator):
    """ We define the integers as a quotient over equivalence class (a, b) ~ (c, d) <=> a + d = b + c """
    def __init__(self):
        pass

    def __str__(self):
        return "ℤ"

    @cached_property
    def generate(self) -> Node:
        # z in N^4, (z[0], z[1]) ~ (z[2], z[3]) <=> z[0] + z[3] = z[1] + z[2]
        nat: Set = unpack(NaturalNumbers().generate)
        z = Set(binding_quantity=(nat, nat, nat, nat), quantor=Quantor.FORALL, nested_depth=0, association='#0')
        condition = Statement(Relation.EQUAL, AddNat.__call__(z[0], z[3]), AddNat.__call__(z[1], z[2]))
        N2 = Set(binding_quantity=(nat, nat))
        equiv_relation = ConditionedSet(N2, condition).generate

        return QuotientSet(equiv_relation).generate

class Rationals(DefinitionGenerator):
    """ We similarly define the rationals over the quotient of (a, b) ~ (c, d) <=> ad = bc """


class Reals(DefinitionGenerator):
    def __init__(self):
        pass

    def __str__(self):
        return 'ℝ'

    @cached_property
    def generate(self) -> Node:
        # TODO: Implement this defintionwise
        try:
            return _GENERATOR_OBJECTS[(type(self), ())]
        except KeyError:
            r = Node(Set(association='ℝ'))
            _GENERATOR_OBJECTS[(type(self), ())] = r
            return r


class Add(OperationDefinitionGenerator):
    def __init__(self, a, b):
        instance_check_and_exception_raise(a, Set)
        self.a = to_statement(a)

        instance_check_and_exception_raise(b, Set)
        self.b = to_statement(b)

        if not unpack(a).subset_of(unpack(Reals().generate)):
            raise Exception(f'{a} is not in reals')

        if not unpack(b).subset_of(unpack(Reals().generate)):
            raise Exception(f'{b} is not in reals')

    def __str__(self):
        return '+'

    @cached_property
    def operation(self) -> Function:
        try:
            return _OPERATION_DEFINITIONS[(type(self), ())]
        except KeyError:
            m = Function(binding_quantity=(Set(binding_quantity=(unpack(Reals().generate), unpack(Reals().generate))),
                                           unpack(Reals().generate)), association='+')
            _OPERATION_DEFINITIONS[(type(self), ())] = m
            return m

    @cached_property
    def generate(self) -> Node:
        return Node(self.operation).insert_argument(reduce(self.a), reduce(self.b))


class Multiply(OperationDefinitionGenerator):
    def __init__(self, a, b):
        instance_check_and_exception_raise(a, Set)
        self.a = to_statement(a)

        instance_check_and_exception_raise(b, Set)
        self.b = to_statement(b)

        if not unpack(a).subset_of(unpack(Reals().generate)):
            raise Exception(f'{a} is not in reals')

        if not unpack(b).subset_of(unpack(Reals().generate)):
            raise Exception(f'{b} is not in reals')

    def __str__(self):
        return '⋅'

    @cached_property
    def operation(self) -> Function:
        try:
            return _OPERATION_DEFINITIONS[(type(self), ())]
        except KeyError:
            m = Function(binding_quantity=(Set(binding_quantity=(unpack(Reals().generate), unpack(Reals().generate))), unpack(Reals().generate)), association='⋅')
            _OPERATION_DEFINITIONS[(type(self), ())] = m
            return m

    @cached_property
    def generate(self) -> Node:
        return Node(self.operation).insert_argument(reduce(self.a), reduce(self.b))


_OPERATION_DEFINITIONS: Dict[Tuple[type, Tuple[Set, ...]], Function] = {}
_GENERATOR_OBJECTS: Dict[Tuple[type, Tuple[Set, ...]], Node] = {}
