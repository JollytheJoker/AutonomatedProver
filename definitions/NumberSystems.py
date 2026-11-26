from functools import cached_property
from typing import Tuple, overload
from Statement import Statement, LogicalOperation, Relation
from MObject import Set, Quantor, Function, Object
from ExpressionTree import Node
from benchmark_proofs.setTheory import empty_set
from definitions.functions import QuotientSet
from definitions.properties import Property, instance_check_and_exception_raise, to_statement, \
    DefinitionGenerator, unpack, get_codomain, OperationDefinitionGenerator, FunctionDefinitionGenerator, \
    NODE_DEFINITIONS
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
        natural_numbers = Set(association='ℕ')
        J = Set()
        NODE_DEFINITIONS[Node(natural_numbers)] = Statement(LogicalOperation.AND, Statement(InductiveSet(natural_numbers)), Statement(LogicalOperation.IMPLIES, Statement(InductiveSet(J)), Statement(Subsetq(natural_numbers, J))))
        return Node(natural_numbers)

class Zero(DefinitionGenerator):
    """ 0:=emtpy_set """
    def __init__(self, natural_numbers: NaturalNumbers):
        if not isinstance(natural_numbers, NaturalNumbers):
            raise Exception(f"Natural numbers must be of instanstance Natural numbers")
        self.nat = natural_numbers

    def __str__(self):
        return '0'

    @cached_property
    def generate(self) -> Tuple[Set, Statement]:
        zero = Set(binding_quantity=(unpack(self.nat.generate), ), nested_depth=0, association='0')
        return zero, NotEmptySet(zero).definition().negation


def _in_natural_numbers(k):
    if not unpack(k).variable or unpack(k).subset_of(unpack(NaturalNumbers.generate)):
        raise Exception(f"{k} is not a positive integer")


class SuccessorFunction(FunctionDefinitionGenerator):
    def __init__(self):
        pass

    def __str__(self):
        return f'Successor'

    @cached_property
    def operation(self):
        nat = unpack(NaturalNumbers.generate)
        return Function(binding_quantity=(nat, nat), association='Suc')

    @classmethod
    def __call__(cls, _number) -> Statement:
        instance_check_and_exception_raise(_number, Set)
        number: Set = unpack(_number)

        _in_natural_numbers(number)

        succ_set = SingleElementSet(number).generate
        succ = SetUnion(number, succ_set).generate

        return Statement(succ)


# TODO: Implement peano-strucutre?


class AddNat(FunctionDefinitionGenerator):
    def __init__(self):
        pass

    def __str__(self):
        return '+'

    @cached_property
    def operation(self) -> Function:
        nat: Set = unpack(NaturalNumbers.generate)
        return Function(binding_quantity=(Set(binding_quantity=(nat, nat)), nat), association='+')

    @classmethod
    def __call__(clc, _a, _b):
        """ a + b := S^b(a) """
        instance_check_and_exception_raise(_a, Set)
        instance_check_and_exception_raise(_b, Set)
        a = to_statement(_a)
        b = to_statement(_b)
        if not _in_natural_numbers(a):
            raise Exception(f'{a} is not a positive integer')
        if not _in_natural_numbers(b):
            raise Exception(f'{b} is not a positive integer')

        # TODO: Implement reccursive structure here with edge weigth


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
        nat: Set = unpack(NaturalNumbers.generate)
        z = Set(binding_quantity=(nat, nat, nat, nat), quantor=Quantor.FORALL, nested_depth=0, association='#0')
        condition = Statement(Relation.EQUAL, AddNat.__call__(z[0], z[3]), AddNat.__call__(z[1], z[2]))
        N2 = Set(binding_quantity=(nat, nat))
        equiv_relation = ConditionedSet(N2, condition).generate

        return QuotientSet(equiv_relation).generate


class Multiply(FunctionDefinitionGenerator):
    def __init__(self):
        pass

    def __str__(self):
        return '+'

    @cached_property
    def operation(self) -> Function:
        nat: Set = unpack(NaturalNumbers.generate)
        return Function(binding_quantity=(Set(binding_quantity=(nat, nat)), nat), association='+')

    @classmethod
    def __call__(clc, _a, _b):
        """ a + b := S^b(a) """
        instance_check_and_exception_raise(_a, Set)
        instance_check_and_exception_raise(_b, Set)
        a = to_statement(_a)
        b = to_statement(_b)
        if not _in_natural_numbers(a):
            raise Exception(f'{a} is not a positive integer')
        if not _in_natural_numbers(b):
            raise Exception(f'{b} is not a positive integer')

        # TODO: Implement reccursive structure here with edge weigth


class Rationals(DefinitionGenerator):
    """ We similarly define the rationals over the quotient of (a, b) ~ (c, d) <=> ad = bc """






