from abc import abstractmethod
from functools import cached_property
from typing import Tuple, overload, Union
from Statement import Statement, LogicalOperation, Relation, Property
from MObject import Set, Quantor, Function, Object
from ExpressionTree import Node
from definitions.properties import instance_check_and_exception_raise, to_statement, \
    DefinitionGenerator, unpack, get_codomain, OperationDefinitionGenerator, get_domain
from definitions.setTheory import EmptySet, SetFamilyUnion, SetIntersection, SetCompliment, Subsetq, SetDifference, \
    SetEqual, PreimageSet


def _build_and_combined_statement(*conditions: Union[Statement, Property]):
    if len(conditions) < 2:
        raise Exception(f"Can't create with less than two conditions")
    res = conditions[0]
    for c in conditions[1:]:
        if isinstance(c, Property):
            c = Statement(c)
        res = Statement(LogicalOperation.AND, res, c)
    return res


class Topology(Property):
    """
    A topology \tau on X is a subset of P(X), such that:
    1. The emptySet, X in \tau
    2. FamilyUnion of any sets in \tau in \tau
    3. Intersection of sets n \tau in \tau
    """
    def __init__(self, X, tau):
        instance_check_and_exception_raise(X, Set)
        self.X = to_statement(X)

        instance_check_and_exception_raise(tau, Set)
        self.tau = to_statement(tau)

        # Either tau is the direct power set of X
        if unpack(tau).binding_quantity[0].subset_of(unpack(X)) and unpack(tau).nested_depth == unpack(X).nested_depth + 1:
            pass
        # Or tau is a subset of the power set of X
        elif unpack(tau).super_set.binding_quantity[0].subset_of(unpack(X)) and unpack(tau).super_set.nested_depth == unpack(X).nested_depth + 1:
            pass
        else:
            raise Exception(f"{tau} is not in the powerSet of X")

    def __str__(self):
        return f'Topology({self.X}, {self.tau})'

    def __repr__(self):
        return f'Topology({self.X}, {self.tau})'

    def definition(self) -> Statement:
        # empty, X in \tau
        empty, cond1 = EmptySet().generate
        cond2 = Statement(Relation.ELEMENTOF, to_statement(empty), self.tau)
        cond3 = Statement(Relation.ELEMENTOF, self.X, self.tau)

        # FamilyUnion of any sets in \tau in \tau
        '''index_set = Set()
        generator_function = Function(binding_quantity=(index_set, unpack(self.tau)))
        set_family, cond4 = SetFamilyUnion(index_set, generator_function).generate
        cond5 = Statement(Relation.ELEMENTOF, Statement(set_family), self.tau)'''

        # Intersection of sets n \tau in \tau
        A = Set(binding_quantity=(unpack(self.tau), ), quantor=Quantor.FORALL)
        B = Set(binding_quantity=(unpack(self.tau), ), quantor=Quantor.FORALL)
        intersection, cond6 = SetIntersection(A, B).generate
        cond7 = Statement(Relation.ELEMENTOF, Statement(intersection), self.tau)

        return _build_and_combined_statement(cond1, cond2, cond3, cond6, cond7) #cond4, cond5, cond6, cond7)


class Finer(Property):
    """ tau1 is finer than tau2 if tau2 subsetq tau1 """
    def __init__(self, X, tau1, tau2):
        self.topology1 = Topology(X, tau1)
        self.topology2 = Topology(X, tau2)

    def __str__(self):
        return f"{self.topology1} finer than {self.topology2}"

    def definition(self) -> Statement:
        return Subsetq(self.topology2.tau, self.topology1.tau).definition()


class Coarser(Property):
    """ tau1 is coarser than tau2 if tau1 subsetq tau2 """

    def __init__(self, X, tau1, tau2):
        self.topology1 = Topology(X, tau1)
        self.topology2 = Topology(X, tau2)

    def __str__(self):
        return f"{self.topology1} finer than {self.topology2}"

    def definition(self) -> Statement:
        return Subsetq(self.topology1.tau, self.topology2.tau).definition()


class SetPropertyInTopology(Property):
    def __init__(self, x, y, z=None):
        """
        Either (set in X, X, tau)
        Or (set in X, Topology)
        """
        instance_check_and_exception_raise(x, Set)
        self.U = to_statement(x)

        if isinstance(y, Topology):
            self.topology = y
        else:
            self.topology = Topology(y, z)

        if not unpack(x).subset_of(unpack(self.topology.X)):
            raise Exception(f"{x} is not in the topology")

    @abstractmethod
    def __str__(self):
        pass

    @abstractmethod
    def definition(self) -> Statement:
        pass


class OpenSet(SetPropertyInTopology):
    """ A Set U subsetq X is open if U in \tau for (X, \tau) """
    def __str__(self):
        return f'OpenSet({self.U} on {self.topology})'

    def definition(self) -> Statement:
        return Statement(Relation.ELEMENTOF, self.U, self.topology.tau)


class ClosedSet(SetPropertyInTopology):
    """ A Set U subsetq X is closed if X \ U in \tau for (X, \tau) """
    def __str__(self):
        return f'ClosedSet({self.U} on {self.topology})'

    def definition(self) -> Statement:
        compliment_set, condition = SetCompliment(self.U, self.topology.X).generate
        return Statement(LogicalOperation.AND, Statement(Relation.ELEMENTOF, Statement(compliment_set), self.topology.tau), condition)


class PointSetProperty(Property):
    def __init__(self, x, y, z, w=None):
        """
        Either (set in X, element of X, X, tau)
        Or (set in X, element of X, Topology)
        """
        instance_check_and_exception_raise(x, Set)
        self.U = to_statement(x)

        instance_check_and_exception_raise(y, Set)
        self.x = to_statement(y)

        if isinstance(z, Topology):
            self.topology = z
        else:
            self.topology = Topology(z, w)

        if not unpack(x).subset_of(self.topology.X):
            raise Exception(f"{x} is not a subset of {self.topology.X}")

        if unpack(y).nested_depth != 0 or not unpack(y).subset_of(unpack(self.topology.X)):
            raise Exception(f"{y} is not an elemnent of {self.topology.X}")

    @abstractmethod
    def __str__(self):
        pass

    @abstractmethod
    def definition(self) -> Statement:
        pass

class Neighbourhood(PointSetProperty):
    """ A set N subsetq X is a neighbourhood of x in X if there exists an open set U, such that x in U subset N """
    def __str__(self):
        return f'Neighbourhood({self.U} of {self.x} on {self.topology})'

    def definition(self) -> Statement:
        set_U = Set(binding_quantity=(unpack(self.topology.X), ), quantor=Quantor.EXISTS)
        return _build_and_combined_statement(Statement(Relation.ELEMENTOF, self.x, to_statement(set_U)), OpenSet(set_U, self.topology), Subsetq(set_U, self.U))


class OpenNeighbourhood(PointSetProperty):
    """ An open neighbourhood of x is an open set U, such that x in U """
    def __str__(self):
        return f'OpenNeighbourhood({self.U} of {self.x} on {self.topology})'

    def definition(self) -> Statement:
        return Statement(LogicalOperation.AND, Statement(OpenSet(self.U, self.topology)), Statement(Relation.ELEMENTOF, self.x, self.U))


class NeighbourhoodBasis(Property):
    def __init__(self, x, y, z, w=None):
        """
        Either (set in P(X), element of X, X, tau)
        Or (set in P(X), element of X, Topology)
        """
        instance_check_and_exception_raise(x, Set)
        self.Bx = to_statement(x)

        instance_check_and_exception_raise(y, Set)
        self.x = to_statement(y)

        if isinstance(z, Topology):
            self.topology = z
        else:
            self.topology = Topology(z, w)

        # Either Bx is the powerset of X
        if unpack(x).binding_quantity[0].subset_of(unpack(self.topology.X)) and unpack(x).nested_depth == unpack(self.topology.X).nested_depth + 1:
            pass
        # Or tau is a subset of the power set of X
        elif unpack(x).super_set.binding_quantity[0].subset_of(unpack(self.topology.X)) and unpack(x).super_set.nested_depth == unpack(self.topology.X).nested_depth + 1:
            pass
        else:
            raise Exception(f"{x} is not in the powerSet of X")

        if unpack(y).nested_depth != 0 or not unpack(y).subset_of(unpack(self.topology.X)):
            raise Exception(f"{y} is not an elemnent of {self.topology.X}")

    def __str__(self):
        return f'NeighbourhoodBasis({self.Bx} of {self.x} on {self.topology})'

    def definition(self) -> Statement:
        """ For all Neighbourhoods W of x, there exists B in Bx such that B subsetq W """
        set_W = Set(binding_quantity=(unpack(self.topology.X), ), quantor=Quantor.FORALL)
        set_B = Set(binding_quantity=(unpack(self.Bx), ), nested_depth=0, quantor=Quantor.EXISTS)
        return Statement(LogicalOperation.IMPLIES, Statement(Neighbourhood(set_W, self.x, self.topology)), Statement(Subsetq(set_B, set_W)))


# TODO: Accumulation points, isolated points, derived set
class AccumulationPoint(PointSetProperty):
    def __str__(self):
        return f"AccumulationPoint({self.x} of {self.U} on {self.topology})"

    def definition(self) -> Statement:
        """ x element of X is an accumulation point of U subsetq X if  """
        pass

class SetDefinitionInTopology(DefinitionGenerator):
    def __init__(self, x, y, z=None):
        """
        Either (set in X, X, tau)
        Or (set in X, Topology)
        """
        instance_check_and_exception_raise(x, Set)
        self.U = to_statement(x)

        if isinstance(y, Topology):
            self.topology = y
        else:
            self.topology = Topology(y, z)

        if not unpack(x).subset_of(unpack(self.topology.X)):
            raise Exception(f"{x} is not in the topology")

    @abstractmethod
    def __str__(self):
        pass

    @abstractmethod
    @cached_property
    def generate(self) -> Tuple[Node, Statement]:
        pass


class Interior(SetDefinitionInTopology):
    # TODO: Check definition
    """ int(U) subsetq U: forall V in U: V subsetq int(U) """
    def __str__(self):
        return f'Interior({self.U} on {self.topology})'

    @cached_property
    def generate(self) -> Tuple[Node, Statement]:
        int_U = Set(binding_quantity=(unpack(self.U), ))
        return Node(int_U), Statement(Subsetq(Set(binding_quantity=(unpack(self.U), ), quantor=Quantor.FORALL), to_statement(int_U)))


class Closure(SetDefinitionInTopology):
    # TODO: Check definition
    """ U subsetq closure(U) subset X closed: forall V in X: U subsetq V and V closed => closure(U) subsetq V """
    def __str__(self):
        return f'Closure({self.U} on {self.topology})'

    @cached_property
    def generate(self) -> Tuple[Node, Statement]:
        closure_U = Set(binding_quantity=(unpack(self.topology.X), ))
        set_V = Set(binding_quantity=(unpack(self.topology.X), ), quantor=Quantor.FORALL)
        cond1 = Subsetq(self.U, closure_U)
        cond2 = ClosedSet(closure_U, self.topology)
        cond3 = Subsetq(self.U, set_V)
        cond4 = ClosedSet(set_V, self.topology)
        return Node(closure_U), _build_and_combined_statement(cond1, cond2, cond3, cond4, Subsetq(closure_U, set_V))


class Boundary(SetDefinitionInTopology):
    """ boundary(U) = closure(U) \ inerior(U) """
    def __str__(self):
        return f'Boundary({self.U} on {self.topology})'

    @cached_property
    def generate(self) -> Tuple[Node, Statement]:
        closure_U, cond1 = Closure(self.U, self.topology).generate
        interior_U, cond2 = Interior(self.U, self.topology).generate
        boundary_U, cond3 = SetDifference(closure_U, interior_U).generate
        return boundary_U, _build_and_combined_statement(cond1, cond2, cond3)


class Dense(SetPropertyInTopology):
    """ U in X is dense if closure(U) = X """
    def __str__(self):
        return f"Dense({self.U})"

    def definition(self) -> Statement:
        closure_U, condition = Closure(self.U, self.topology)
        return Statement(LogicalOperation.AND, Statement(SetEqual(closure_U, self.topology.X)), condition)


class NowhereDnese(SetPropertyInTopology):
    """ U in X is nowhere dnese if interior(U) = {} """
    def __str__(self):
        return f"NowhereDense({self.U})"

    def definition(self) -> Statement:
        interior_U, condition = Interior(self.U, self.topology)
        # TODO: Add empty set condition here
        return Statement(LogicalOperation.AND, Statement(SetEqual(interior_U, EmptySet().generate[0])), condition)


class Continous(Property):
    def __init__(self, function, topology1: Topology, topology2: Topology):
        instance_check_and_exception_raise(function, Function)
        self.function = to_statement(function)

        if not isinstance(topology1, Topology):
            raise Exception(f"{topology1} must be a topology")
        if not isinstance(topology2, Topology):
            raise Exception(f"{topology2} must be a topology")
        self.top1 = topology1
        self.top2 = topology2

        if not unpack(function).binding_quantity[0].subset_of(unpack(topology1.X)):
            raise Exception(f"{function} does not map from {topology1.X}")
        if not unpack(function).binding_quantity[1].subset_of(unpack(topology2.X)):
            raise Exception(f"{function} does not map to {topology2.X}")

    def __str__(self):
        return f'Continous({self.function} on {self.top1}, {self.top2})'

    def definition(self) -> Statement:
        """ The preimage of every open subset U of Y is open in X for f:X->Y """
        set_U = Set(binding_quantity=(unpack(self.top2.X), ), quantor=Quantor.FORALL)
        preimage, condition = PreimageSet(set_U, self.function).generate
        return Statement(LogicalOperation.AND, Statement(LogicalOperation.IMPLIES, Statement(OpenSet(set_U, self.top2)), Statement(OpenSet(preimage, self.top1))), condition)


''' Exmaples '''
class DiscreteTopology(DefinitionGenerator):
    def __init__(self, x):
        instance_check_and_exception_raise(x, Set)
        self.X = x

    def __str__(self):
        return f'Topology({self.X}, P({self.X}))'

    @cached_property
    def generate(self) -> Tuple[Node, Statement]:
        """ \tau = P(X) """
        # TODO: FIX
        tau = unpack(self.X).powerSet
        return Node(tau), Statement()
