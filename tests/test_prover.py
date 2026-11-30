from dataclasses import replace
from GraphBuilder import GraphBuilder
import pytest
from Prover import Prover, find_implicit_simplifications_from_axioms_definitions
from MObject import Function, Set, Quantor
from CommonStatements import continuous, DEFINITIONS, topolgy, _is_topology, transitiv, logical_axioms, inverse
from ExpressionTree import Node
from Statement import Relation, LogicalOperation, Bool, Statement, canonicalize_ac
from definitions.Topology import Topology, Continous
from definitions.setTheory import PreimageSet, SetEqual


def test_prove_on_continuity():
    '''X = Set(association='X')
    tx = topolgy(X)
    tx = replace(tx, association='tx')
    Y = Set(association='Y')
    ty = topolgy(Y)
    ty = replace(ty, association='ty')
    Z = Set(association='Z')
    tz = topolgy(Z)
    tz = replace(tz, association='tz')

    f = Function(binding_quantity=(X, Y), association='f')
    g = Function(binding_quantity=(Y, Z), association='g')
    f_inv, f_inv_cond = inverse(f)
    g_inv, g_inv_cond = inverse(g)

    cf, _ = continuous(f, tx, ty, f_inv)
    cg, _ = continuous(g, ty, tz, g_inv)

    # g(f)
    gf_graph = GraphBuilder()
    f_node = gf_graph.add_node(f, 0)
    g_node = gf_graph.add_node(g, 1, Z)

    edge = gf_graph.add_edge(to_node=f_node, weight=1, from_node=g_node)

    gf_graph.add_edge_to_slot(g_node, edge, 0)
    gf_graph.set_root_node(g_node)

    # f^-1(g^-1)
    gf_inv_graph = GraphBuilder()
    f_inv_node = gf_inv_graph.add_node(f_inv, 1, X)
    g_inv_node = gf_inv_graph.add_node(g_inv, 0)

    edge = gf_inv_graph.add_edge(to_node=g_inv_node, weight=1, from_node=f_inv_node)

    gf_inv_graph.add_edge_to_slot(f_inv_node, edge, 0)
    gf_inv_graph.set_root_node(f_inv_node)

    cgf, conditions = continuous(gf_graph.build(), tx, tz, gf_inv_graph.build())

    trans = transitiv(LogicalOperation.IMPLIES)

    prover = Prover((cf, cg, trans), cgf, axioms=logical_axioms)

    assert prover.prove() != (None, )

    insufficient_prover = [Prover((), cgf), Prover((cf, ), cgf), Prover((cg, ), cgf), Prover((trans, ), cgf), Prover((cf, cg), cgf), Prover((cf, trans), cgf), Prover((cg, trans), cgf)]
    for u_prover in insufficient_prover:
        assert u_prover.prove() == (None, )'''

    X = Set(association='X')
    Y = Set(association='Y')
    Z = Set(association='Z')
    tauX = Set(binding_quantity=(X,), nested_depth=2, association='tau_X')
    tauY = Set(binding_quantity=(Y,), nested_depth=2, association='tau_Y')
    tauZ = Set(binding_quantity=(Z,), nested_depth=2, association='tau_Z')
    topX = Topology(X, tauX)
    topY = Topology(Y, tauY)
    topZ = Topology(Z, tauZ)
    f = Function(binding_quantity=(X, Y), association='f')
    g = Function(binding_quantity=(Y, Z), association='g')
    gf = Node(g).insert_argument(f)

    # Preimage proof
    Vy = Set(binding_quantity=(Y,), quantor=Quantor.FORALL, association='Vy')
    Vz1 = Set(binding_quantity=(Z,), quantor=Quantor.FORALL, association='Vz1')
    Vz2 = Set(binding_quantity=(Z,), quantor=Quantor.FORALL, association='Vz2')
    c1 = PreimageSet(Vy, f)
    c2 = PreimageSet(Vz1, g)
    goal = PreimageSet(Vz2, gf)

    stage1 = next(
        goal.generator_definition.simplify(c2.generator_definition.child_right, c2.generator_definition.child_left))
    stage2 = next(stage1.simplify(c1.generator_definition.child_right, c1.generator_definition.child_left))

    A = stage2.child_left.child_right
    B = stage2.child_right.child_right
    under_application = next(stage2.simplify(SetEqual(A, B).definition(), Statement(Relation.EQUAL, A, B)))

    # Continuouty prove
    cf = Continous(f, topX, topY).definition()
    cg = Continous(g, topY, topZ).definition()
    cgf = Continous(gf, topX, topZ).definition()

    trans = transitiv(LogicalOperation.IMPLIES)

    '''res = list(trans.simplify(cgf.child_left, Statement(Bool.AMBIGUOUS), allow_non_injective_mappings=False, allow_bool_val_replacement=1, allow_self_node_size_increase=True))[2].child_left
    print('transitivity: ', res)

    res = next(res.simplify(cg.child_left, Statement(Bool.TRUE), allow_non_injective_mappings=False, allow_bool_val_replacement=1, allow_self_node_size_increase=True)).child_right

    # Simplify with under_application
    print('cg: ', res)
    res = next(res.simplify(under_application.child_left, under_application.child_right))
    print(res)

    print(next(res.simplify(cf.child_left, Statement(Bool.TRUE), allow_non_injective_mappings=False, allow_bool_val_replacement=1, allow_self_node_size_increase=True)))
    '''

    prover = Prover(statements=(cf, cg, under_application, trans), initial_state=cgf, axioms=logical_axioms)
    assert prover.prove() != (None, )


def test_on_logical():
    return
    from benchmark_proofs.logical import benchmark_statements
    from definitions.logic import logical_definitions, logical_axioms

    # Generate implicit axioms
    implicit_axioms = find_implicit_simplifications_from_axioms_definitions(logical_definitions, logical_axioms)

    # Convert logical axioms to statements (s, t) -> s \equiv t
    given_logic = tuple([Statement(LogicalOperation.EQUAL, s, t) for s, t in logical_axioms + implicit_axioms])

    for s in given_logic:
        print(s)

    prover = Prover(statements=given_logic, initial_state=s1, definitions=logical_definitions)

    print(prover.prove())
