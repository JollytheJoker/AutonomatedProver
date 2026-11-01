from dataclasses import replace
from GraphBuilder import GraphBuilder
import pytest
from Prover import Prover, find_implicit_simplifications_from_axioms_definitions
from MObject import Function, Set, Quantor
from CommonStatements import continuous, DEFINITIONS, topolgy, _is_topology, transitiv, logical_axioms, inverse
from ExpressionTree import Node
from Statement import Relation, LogicalOperation, Bool, Statement, canonicalize_ac


def test_prove_on_continuity():
    X = Set(association='X')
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
        assert u_prover.prove() == (None, )


def test_on_logical():
    from benchmark_proofs.logical import s1
    from definitions.logic import logical_definitions, logical_axioms

    # Generate implicit axioms
    implicit_axioms = find_implicit_simplifications_from_axioms_definitions(logical_definitions, logical_axioms)

    # Convert logical axioms to statements (s, t) -> s \equiv t
    given_logic = tuple([Statement(LogicalOperation.EQUAL, s, t) for s, t in logical_axioms + implicit_axioms])

    for s in given_logic:
        print(s)

    prover = Prover(statements=given_logic, initial_state=s1, definitions=logical_definitions)

    print(prover.prove())
