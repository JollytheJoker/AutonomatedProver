from abc import abstractmethod
from functools import cached_property
from typing import Tuple, overload, Union
from Statement import Statement, LogicalOperation, Relation, Property
from MObject import Set, Quantor, Function, Object
from ExpressionTree import Node
from definitions.properties import instance_check_and_exception_raise, to_statement, \
    DefinitionGenerator, unpack, get_codomain, OperationDefinitionGenerator, get_domain, build_and_combined_statement, \
    NODE_DEFINITIONS
from definitions.setTheory import EmptySet, SetFamilyUnion, SetIntersection, SetCompliment, Subsetq, SetDifference, \
    SetEqual, PreimageSet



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
        try:
            to_statement(tau)
        except Exception:

            n = Node(tau)
            Statement(n)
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
        empty = EmptySet().generate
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
        intersection = SetIntersection(A, B).generate
        cond7 = Statement(Relation.ELEMENTOF, Statement(intersection), self.tau)

        return build_and_combined_statement(cond2, cond3, cond7) #cond4, cond5, cond6, cond7)

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        X
        powerSet of X
        """
        X = Set()
        power_set = X.powerSet
        return X, Set(binding_quantity=(power_set, ))


class Finer(Property):
    """ tau1 is finer than tau2 if tau2 subsetq tau1 """
    def __init__(self, X, tau1, tau2):
        self.topology1 = Topology(X, tau1)
        self.topology2 = Topology(X, tau2)

    def __str__(self):
        return f"{self.topology1} finer than {self.topology2}"

    def definition(self) -> Statement:
        return Subsetq(self.topology2.tau, self.topology1.tau).definition()

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        X
        subset of P(X)
        subset of P(X)
        """
        X = Set()
        pX = X.powerSet
        return X, Set(binding_quantity=(pX, )), Set(binding_quantity=(pX, ))

class Coarser(Property):
    """ tau1 is coarser than tau2 if tau1 subsetq tau2 """

    def __init__(self, X, tau1, tau2):
        self.topology1 = Topology(X, tau1)
        self.topology2 = Topology(X, tau2)

    def __str__(self):
        return f"{self.topology1} finer than {self.topology2}"

    def definition(self) -> Statement:
        return Subsetq(self.topology1.tau, self.topology2.tau).definition()

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        X
        subset of P(X)
        subset of P(X)
        """
        X = Set()
        pX = X.powerSet
        return X, Set(binding_quantity=(pX,)), Set(binding_quantity=(pX,))

class _SetPropertyInTopology(Property):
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

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        X
        Topology on X
        """
        top_input = Topology.get_example_input()
        top = Topology(*top_input)
        X = top.X.node_function.math_object
        return X, *top_input

class OpenSet(_SetPropertyInTopology):
    """ A Set U subsetq X is open if U in \tau for (X, \tau) """
    def __str__(self):
        return f'OpenSet({self.U} on {self.topology})'

    def definition(self) -> Statement:
        return Statement(Relation.ELEMENTOF, self.U, self.topology.tau)


class ClosedSet(_SetPropertyInTopology):
    """ A Set U subsetq X is closed if X \\ U in tau for (X, tau) """
    def __str__(self):
        return f'ClosedSet({self.U} on {self.topology})'

    def definition(self) -> Statement:
        compliment_set = SetCompliment(self.U, self.topology.X).generate
        return Statement(Relation.ELEMENTOF, Statement(compliment_set), self.topology.tau)


class _PointSetProperty(Property):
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

        if not unpack(x).subset_of(unpack(self.topology.X)):
            raise Exception(f"{x} is not a subset of {self.topology.X}")

        if unpack(y).nested_depth != 0 or not unpack(y).subset_of(unpack(self.topology.X)):
            raise Exception(f"{y} is not an element of {self.topology.X}")

    @abstractmethod
    def __str__(self):
        pass

    @abstractmethod
    def definition(self) -> Statement:
        pass

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        subset of X
        element of X
        Topology on X
        """
        top_input = Topology.get_example_input()
        top = Topology(*top_input)
        X = top.X.node_function.math_object
        return Set(binding_quantity=(X, )), Set(binding_quantity=(X, ), nested_depth=0), *top_input

class Neighbourhood(_PointSetProperty):
    """ A set N subsetq X is a neighbourhood of x in X if there exists an open set U, such that x in U subset N """
    def __str__(self):
        return f'Neighbourhood({self.U} of {self.x} on {self.topology})'

    def definition(self) -> Statement:
        set_U = Set(binding_quantity=(unpack(self.topology.X), ), quantor=Quantor.EXISTS)
        return build_and_combined_statement(Statement(Relation.ELEMENTOF, self.x, to_statement(set_U)), OpenSet(set_U, self.topology), Subsetq(set_U, self.U))


class OpenNeighbourhood(_PointSetProperty):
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

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        set in powerset of X
        element of X
        Topology on X
        """
        top_input = Topology.get_example_input()
        top = Topology(*top_input)
        X = top.X.node_function.math_object
        return Set(binding_quantity=(X.powerSet,)), Set(binding_quantity=(X,), nested_depth=0), *top_input


# TODO: Accumulation points, isolated points, derived set
class AccumulationPoint(_PointSetProperty):
    def __str__(self):
        return f"AccumulationPoint({self.x} of {self.U} on {self.topology})"

    def definition(self) -> Statement:
        """ x element of X is an accumulation point of U subsetq X if  """
        pass

class _SetDefinitionInTopology(DefinitionGenerator):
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

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        subset of X
        Topology on X
        """
        top_input = Topology.get_example_input()
        top = Topology(*top_input)
        X = top.X.node_function.math_object
        return Set(binding_quantity=(X,)), *top_input


class Interior(_SetDefinitionInTopology):
    # TODO: Check definition
    """ int(U) subsetq U: forall V in U: V subsetq int(U) """
    def __str__(self):
        return f'Interior({self.U} on {self.topology})'

    @cached_property
    def generate(self) -> Node:
        int_U = Set(binding_quantity=(unpack(self.U), ))
        NODE_DEFINITIONS[Node(int_U)] = Statement(Subsetq(Set(binding_quantity=(unpack(self.U), ), quantor=Quantor.FORALL), to_statement(int_U)))
        return Node(int_U)


class Closure(_SetDefinitionInTopology):
    # TODO: Check definition
    """ U subsetq closure(U) subset X closed: forall V in X: U subsetq V and V closed => closure(U) subsetq V """
    def __str__(self):
        return f'Closure({self.U} on {self.topology})'

    @cached_property
    def generate(self) -> Node:
        closure_U = Set(binding_quantity=(unpack(self.topology.X), ))
        set_V = Set(binding_quantity=(unpack(self.topology.X), ), quantor=Quantor.FORALL)
        cond1 = Subsetq(self.U, closure_U)
        cond2 = ClosedSet(closure_U, self.topology)
        cond3 = Subsetq(self.U, set_V)
        cond4 = ClosedSet(set_V, self.topology)

        NODE_DEFINITIONS[Node(closure_U)] = build_and_combined_statement(cond1, cond2, cond3, cond4, Subsetq(closure_U, set_V))
        return Node(closure_U)


class Boundary(_SetDefinitionInTopology):
    """ boundary(U) = closure(U) \\ inerior(U) """
    def __str__(self):
        return f'Boundary({self.U} on {self.topology})'

    @cached_property
    def generate(self) -> Node:
        closure_U = Closure(self.U, self.topology).generate
        interior_U = Interior(self.U, self.topology).generate
        boundary_U = SetDifference(closure_U, interior_U).generate
        return boundary_U


class Dense(_SetPropertyInTopology):
    """ U in X is dense if closure(U) = X """
    def __str__(self):
        return f"Dense({self.U})"

    def definition(self) -> Statement:
        closure_U = Closure(self.U, self.topology).generate
        return Statement(SetEqual(closure_U, self.topology.X))


class NowhereDnese(_SetPropertyInTopology):
    """ U in X is nowhere dnese if interior(U) = {} """
    def __str__(self):
        return f"NowhereDense({self.U})"

    def definition(self) -> Statement:
        interior_U = Interior(self.U, self.topology).generate.math_object
        return Statement(SetEqual(interior_U, EmptySet().generate))


class Continous(Property):
    def __init__(self, x, y, z, v=None, w=None):
        """
        Either: y, z topologies
        Or: (y, z) topology & (v, w) topology
        """
        instance_check_and_exception_raise(x, Function)
        self.function = to_statement(x)

        if not w:
            if v is not None:
                raise Exception(f"Can't leave out exactly one argument, when creating a continous function")

            if not isinstance(y, Topology):
                raise Exception(f"{y} must be a topology")
            if not isinstance(z, Topology):
                raise Exception(f"{z} must be a topology")
            self.top1 = y
            self.top2 = z
        else:
            self.top1 = Topology(y, z)
            self.top2 = Topology(v, w)

        if not unpack(x).binding_quantity[0].subset_of(unpack(self.top1.X)):
            raise Exception(f"{x} does not map from {self.top1.X}")
        if not unpack(x).binding_quantity[1].subset_of(unpack(self.top2.X)):
            raise Exception(f"{x} does not map to {self.top2.X}")

    def __str__(self):
        return f'Continous({self.function} on {self.top1}, {self.top2})'

    def definition(self) -> Statement:
        """ The preimage of every open subset U of Y is open in X for f:X->Y """
        set_U = Set(binding_quantity=(unpack(self.top2.X), ), quantor=Quantor.FORALL)
        preimage = PreimageSet(set_U, self.function).generate
        return Statement(LogicalOperation.IMPLIES, Statement(OpenSet(set_U, self.top2)), Statement(OpenSet(preimage, self.top1)))

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        function X->Y
        top on X
        top on Y
        """
        top_X_input = Topology.get_example_input()
        top_Y_input = Topology.get_example_input()
        top_X = Topology(*top_X_input)
        top_Y = Topology(*top_Y_input)
        f = Function(binding_quantity=(top_X.X.node_function.math_object, top_Y.X.node_function.math_object))
        return f, *top_X_input, *top_Y_input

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

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        any set
        """
        return (Set(), )

CLASS_TYPES: set[type] = {Topology, Finer, Coarser, OpenSet, ClosedSet, Neighbourhood, OpenNeighbourhood, NeighbourhoodBasis, AccumulationPoint, Interior, Closure, Boundary, Dense, NowhereDnese, Continous, DiscreteTopology}
PROPERTIES: set[type[Property]] = {t for t in CLASS_TYPES if issubclass(t, Property)}
GENERATORS: set[type[DefinitionGenerator]] = {t for t in CLASS_TYPES if issubclass(t, DefinitionGenerator)}

