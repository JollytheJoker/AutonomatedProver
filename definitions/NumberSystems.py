from functools import cached_property
from typing import Tuple, overload
from Statement import Statement, LogicalOperation, Relation
from MObject import Set, Quantor, Function, Object
from ExpressionTree import Node
from benchmark_proofs.setTheory import empty_set
from definitions.properties import Property, instance_check_and_exception_raise, to_statement, \
    DefinitionGenerator, unpack, get_codomain, OperationDefinitionGenerator, FunctionDefinitionGenerator
from definitions.setTheory import SingleElementSet, Subsetq, EmptySet, NotEmptySet, SetUnion


class InductiveSet(Property):
    def __init__(self, input_set):
        instance_check_and_exception_raise(input_set, Set)
        self.input_set = to_statement(input_set)

    def __str__(self):
        return f"InductiveSet({self.input_set})"

    def definition(self) -> Statement:
        """ for all x in I: x U {x} in I """
        x = Set(binding_quantity=(unpack(self.input_set), ), quantor=Quantor.FORALL, nested_depth=0)
        x_set, condition = SingleElementSet(x).generate
        return Statement(LogicalOperation.AND, condition, Statement(Relation.EQUAL, to_statement(x), to_statement(x_set)))


class NaturalNumbers(DefinitionGenerator):
    """ We define the natural numbers as the smallest inductive set """
    def __init__(self):
        pass

    def __str__(self):
        return "ℕ"

    @cached_property
    def generate(self) -> Tuple[Set, Statement]:
        """ Inductive(N) and Inductive(J) => N subsetq J """
        natural_numbers = Set(association='ℕ')
        J = Set()
        return natural_numbers, Statement(LogicalOperation.AND, Statement(InductiveSet(natural_numbers)), Statement(LogicalOperation.IMPLIES, Statement(InductiveSet(J)), Statement(Subsetq(natural_numbers, J)))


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
        zero = Set(binding_quantity=(self.nat.generate[0], ), nested_depth=0, association='0')
        return zero, NotEmptySet(zero).definition().negation


def _in_natural_numbers(k, natural_numbers):
    if not unpack(k).variable or unpack(k).subset_of(natural_numbers.generate[0]):
        raise Exception(f"{k} is not a positive integer")


class SuccessorFunction(FunctionDefinitionGenerator):
    def __init__(self, natural_numbers: NaturalNumbers):
        if not isinstance(natural_numbers, NaturalNumbers):
            raise Exception(f"Natural numbers must be of instanstance Natural numbers")
        self.nat = natural_numbers

    def __str__(self):
        return f'Successor'

    @cached_property
    def operation(self):
        return Function(binding_quantity=(self.nat.generate[0], self.nat.generate[0]))

    def __call__(self, _number) -> Tuple[Statement, Statement]:
        instance_check_and_exception_raise(_number, Set)
        number: Set = unpack(_number)

        _in_natural_numbers(number, self.nat)

        succ_set, condition1 = SingleElementSet(number)
        succ, condition2 = SetUnion(number, succ_set).generate

        return to_statement(succ), Statement(LogicalOperation.AND, condition1, condition2)


# TODO: Implement peano-strucutre?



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


class






