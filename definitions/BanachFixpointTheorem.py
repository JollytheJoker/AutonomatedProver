from typing import Tuple, Union

from Statement import Statement, LogicalOperation, Relation, Property
from MObject import Set, Quantor, Function, Object
from definitions.NumberSystems import Reals, Zero, Add, NaturalNumbers, Multiply
from definitions.properties import instance_check_and_exception_raise, to_statement, unpack, get_codomain, get_domain, \
    build_and_combined_statement, DefinitionGenerator


class MetricSpace(Property):
    def __init__(self, space, metric):
        instance_check_and_exception_raise(space, Set)
        self.space = to_statement(space)

        instance_check_and_exception_raise(metric, Function)
        self.metric = to_statement(metric)
        if not get_domain(self.metric).subset_of(Set(binding_quantity=(unpack(space), unpack(space)))) or not get_codomain(self.metric).subset_of(unpack(Reals().generate)):
            raise Exception(f'Metic does not map from {space}x{space} to the real numbers')

    def __str__(self):
        return f'MetricSpace({self.space}, {self.metric})'

    def definition(self) -> Statement:
        """
        1. d(x,y) = 0 <=> x=y
        2. d(x, y) = d(y, x)
        3. d(x, z) <= d(x, y) + d(y, z)
        """
        x = Set(binding_quantity=(unpack(self.space), ), nested_depth=0, quantor=Quantor.FORALL)
        y = Set(binding_quantity=(unpack(self.space), ), nested_depth=0, quantor=Quantor.FORALL)
        z = Set(binding_quantity=(unpack(self.space), ), nested_depth=0, quantor=Quantor.FORALL)

        dxy = Statement(self.metric.node_function.insert_argument(x, y))
        condition1 = Statement(LogicalOperation.BIIMPLICATION, Statement(Relation.EQUAL, dxy, to_statement(Zero().generate)), Statement(Relation.EQUAL, to_statement(x), to_statement(y)))

        dyx = Statement(self.metric.node_function.insert_argument(y, x))
        condition2 = Statement(Relation.EQUAL, dxy, dyx)

        dxz = Statement(self.metric.node_function.insert_argument(x, z))
        dyz = Statement(self.metric.node_function.insert_argument(y, z))
        condition3 = Statement(Relation.LEQ, dxz, Statement(Add(dxy, dyz).generate))

        return build_and_combined_statement(condition1, condition2, condition3)

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        space: any set
        metric: function from (set x set) -> reals
        """
        X = Set()
        d = Function(binding_quantity=(Set(binding_quantity=(X, X)), Reals().generate.math_object))
        return X, d


class ConvergentSequence(Property):
    def __init__(self, sequence_function, convergence_point, space, metric = None):
        """
        space: either set or MetricSpace object
        metric: either function or None
        """
        instance_check_and_exception_raise(sequence_function, Function)
        self.sequence_function = to_statement(sequence_function)

        instance_check_and_exception_raise(convergence_point, Set)
        self.convergence_point = to_statement(convergence_point)

        if not get_domain(sequence_function) == unpack(NaturalNumbers().generate):
            raise Exception(f'SequenceFunction {sequence_function} must have natural numbers as domain')

        if not isinstance(space, MetricSpace):
            self.metric_space = MetricSpace(space, metric)
        else:
            self.metric_space = space

        if not get_codomain(sequence_function).subset_of(unpack(self.metric_space.space)):
            raise Exception(f'SequenceFunction {sequence_function} must have {space} as codomain')

        if not unpack(convergence_point).variable or not unpack(convergence_point).subset_of(unpack(self.metric_space.space)):
            raise Exception(f'{convergence_point} is not in {space}')

    def __str__(self):
        return f'{self.sequence_function}_n -> {self.convergence_point}'

    def definition(self) -> Statement:
        """ for all e > 0: exists N in N: forall n >= N: d(x_n, x) < e """
        e = to_statement(Set(binding_quantity=(unpack(Reals().generate), ), quantor=Quantor.FORALL, nested_depth=0))
        N = Set(binding_quantity=(unpack(NaturalNumbers().generate), ), quantor=Quantor.EXISTS, nested_depth=0)
        n = Set(binding_quantity=(unpack(NaturalNumbers().generate), ), quantor=Quantor.FORALL, nested_depth=0)

        xn = self.sequence_function.node_function.insert_argument(n)
        dxnx = self.metric_space.metric.node_function.insert_argument(xn, unpack(self.convergence_point))

        return Statement(LogicalOperation.IMPLIES, Statement(Relation.GEQ, to_statement(n), to_statement(N)), Statement(Relation.LE, Statement(dxnx), e))

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        sequence_function: any function from N -> X
        convergence_point: point in X
        space: any metric space (set X)
        """
        space, metric = MetricSpace.get_example_input()
        seq_function = Function(binding_quantity=(NaturalNumbers().generate.math_object, space))
        convergence_point = Set(binding_quantity=(space, ), nested_depth=0)
        return seq_function, convergence_point, space, metric


class CauchySequence(Property):
    def __init__(self, sequence_function, space, metric = None):
        """
        space: either set or MetricSpace object
        metric: either function or None
        """
        instance_check_and_exception_raise(sequence_function, Function)
        self.sequence_function = to_statement(sequence_function)

        if not get_domain(sequence_function) == unpack(NaturalNumbers().generate):
            raise Exception(f'SequenceFunction {sequence_function} must have natural numbers as domain')

        if not isinstance(space, MetricSpace):
            self.metric_space = MetricSpace(space, metric)
        else:
            self.metric_space = space

        if not get_codomain(sequence_function).subset_of(unpack(self.metric_space.space)):
            raise Exception(f'SequenceFunction {sequence_function} must have {space} as codomain')

    def __str__(self):
        return f'CauchySequence({self.sequence_function}_n on {self.metric_space})'

    def definition(self) -> Statement:
        """ for all e > 0: exists N in N: forall n, m >= N: d(x_n, x_m) < e """
        e = to_statement(Set(binding_quantity=(unpack(Reals().generate), ), quantor=Quantor.FORALL, nested_depth=0))
        N = Set(binding_quantity=(unpack(NaturalNumbers().generate), ), quantor=Quantor.EXISTS, nested_depth=0)
        n = Set(binding_quantity=(unpack(NaturalNumbers().generate), ), quantor=Quantor.FORALL, nested_depth=0)
        m = Set(binding_quantity=(unpack(NaturalNumbers().generate),), quantor=Quantor.FORALL, nested_depth=0)

        xn = self.sequence_function.node_function.insert_argument(n)
        xm = self.sequence_function.node_function.insert_argument(m)
        dxnx = self.metric_space.metric.node_function.insert_argument(xn, xm)

        lhs = Statement(LogicalOperation.AND, Statement(Relation.GEQ, to_statement(n), to_statement(N)), Statement(Relation.GEQ, to_statement(m), to_statement(N)))
        return Statement(LogicalOperation.IMPLIES, lhs, Statement(Relation.LEQ, Statement(dxnx), e))

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        sequence_function: any function from N -> X
        space: any metric space (set X)
        """
        space, metric = MetricSpace.get_example_input()
        seq_function = Function(binding_quantity=(NaturalNumbers().generate.math_object, space))
        return seq_function, space, metric


class CompleteMetricSpace(Property):
    def __init__(self, space, metric = None):
        """
        space: either set or MetricSpace object
        metric: either function or None
        """
        if isinstance(space, MetricSpace):
            self.metric_space = space
        else:
            self.metric_space = MetricSpace(space, metric)

    def __str__(self):
        return f'CompleteMetricSpace({self.metric_space})'

    def definition(self) -> Statement:
        """ All cauchy sequences converge """
        xn = Function(binding_quantity=(unpack(NaturalNumbers().generate), unpack(self.metric_space.space)), quantor=Quantor.FORALL)
        x = Set(binding_quantity=(unpack(self.metric_space.space), ), quantor=Quantor.EXISTS, nested_depth=0)
        return Statement(LogicalOperation.IMPLIES, Statement(CauchySequence(xn, self.metric_space)), Statement(ConvergentSequence(xn, x, self.metric_space)))

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        any metric space
        """
        return MetricSpace.get_example_input()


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


class Contraction(Property):
    def __init__(self, function, space, metric = None):
        """
        space: either set or MetricSpace object
        metric: either function or None
        """
        instance_check_and_exception_raise(function, Function)
        self.function = to_statement(function)

        if get_domain(function) != get_codomain(function):
            raise Exception(f'{function} is not a self-image')

        if isinstance(space, MetricSpace):
            self.metric_space = space
        else:
            self.metric_space = MetricSpace(space, metric)

    def __str__(self):
        return f'Contraction({self.function})'

    def definition(self) -> Statement:
        """ exists q in [0, 1) s.t. d(f(x1), f(x2)) < qd(x1, x2) for all x1, x2 in X """
        # TODO: Give bounds to q; use quantor-orientation logic!
        q = Set(binding_quantity=(unpack(Reals().generate), ), nested_depth=0, quantor=Quantor.EXISTS)
        X = unpack(self.metric_space.space)
        x1 = Set(binding_quantity=(X, ), nested_depth=0, quantor=Quantor.FORALL)
        x2 = Set(binding_quantity=(X, ), nested_depth=0, quantor=Quantor.FORALL)
        fx1 = self.function.insert_argument(x1)
        fx2 = self.function.insert_argument(x2)
        dfx1fx2 = self.metric_space.metric.insert_argument(fx1, fx2)
        dx1x2 = self.metric_space.metric.insert_argument(x1, x2)
        return Statement(Relation.LEQ, dfx1fx2, Statement(Multiply(q, dx1x2).generate))

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        any function (X -> X)
        metic space on X
        """
        space, metric = MetricSpace.get_example_input()
        f = Function(binding_quantity=(space, space))
        return f, space, metric

class ExistanceTheorem(Property):
    """ If f is a contraction on (X, d), then there exsits a fixpoint x* in X of f """
    def __init__(self, function, space, metric = None):
        """
        space: either set or MetricSpace object
        metric: either function or None
        """
        instance_check_and_exception_raise(function, Function)
        self.function = to_statement(function)

        if get_domain(function) != get_codomain(function):
            raise Exception(f'{function} is not a self-image')

        if isinstance(space, CompleteMetricSpace):
            self.metric_space = space
        else:
            self.metric_space = CompleteMetricSpace(space, metric)

        self._contraction = Contraction(self.function, self.metric_space)

    def __str__(self):
        return f'ExistanceBanachFixpointTheorem({self.function} on {self.metric_space})'

    def definition(self) -> Statement:
        """ there exists x such that f(x)=x """
        x = Set(binding_quantity=(unpack(self.metric_space.space), ), nested_depth=0, quantor=Quantor.EXISTS)
        return Statement(Fixpoint(self.function, x))


CLASS_TYPES: set[type] = {MetricSpace, ConvergentSequence, CauchySequence, CompleteMetricSpace, Fixpoint, Contraction}
PROPERTIES: set[type[Property]] = {t for t in CLASS_TYPES if issubclass(t, Property)}
GENERATORS: set[type[DefinitionGenerator]] = {t for t in CLASS_TYPES if issubclass(t, DefinitionGenerator)}