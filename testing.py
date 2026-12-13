import copy
from copy import replace
from CommonStatements import transitiv
from ExpressionTree import Edge, ArgumentSlot
from GraphBuilder import get_builder
from Knuth_Bendix_Algorithm import reducde_statement_modulo_directed_axioms
from Statement import LogicalOperation, Statement, Bool, MetaObject, ReplacementTrace, create_shadow_version
from benchmark_proofs.logical import benchmark_statements
from Prover import Prover, update_relation, replace_all_recursion_less
from definitions.NumberSystems import SuccessorFunction
from definitions.functions import Injective, Composition
from definitions.logic import logical_axioms, logical_definitions
from definitions.setTheory import *
from definitions.Topology import *
from definitions.BanachFixpointTheorem import *
from MObject import Set

converted_axioms = []
for s, t in logical_axioms:
    converted_axioms.append(Statement(LogicalOperation.EQUAL, s, t))

# TODO: Only generate negated replacement_list when test was successfull
'''# Missing: 8, 10
n = 11
prover = Prover(statements=tuple(converted_axioms), initial_state=benchmark_statements[n], definitions=logical_definitions, axioms=logical_axioms)

print(benchmark_statements[n])
print(reducde_statement_modulo_directed_axioms(benchmark_statements[n], logical_axioms))
# print(prover.prove(print_trace=False))

P = Statement(MetaObject(Statement, name='P'))
Q = Statement(MetaObject(Statement, name='Q'))
# T xor (P xor (P and (Q xor (P xor (Q and P)))))
s = Statement(LogicalOperation.XOR, Statement(Bool.TRUE), Statement(LogicalOperation.XOR, P, Statement(LogicalOperation.AND, P, Statement(LogicalOperation.XOR, Q, Statement(LogicalOperation.XOR, P, Statement(LogicalOperation.AND, Q, P))))))

'''

X, Y, Z = Set(), Set(), Set()
f = Function(binding_quantity=(X, Y), association='f')
g = Function(binding_quantity=(Y, Z), association='g')
injective_f = Statement(Injective(f))
injective_g = Statement(Injective(g))
trans = transitiv(LogicalOperation.IMPLIES)

gf = Composition(f, g).generate
injective_gf = Statement(Injective(gf))

prover = Prover((injective_f, injective_g, trans), injective_gf)
prover.prove(print_trace=True)



'''# BanachFixpointTheorem
X = Set(association='X')
reals: Set = unpack(Reals().generate)
d = Function(binding_quantity=(Set(binding_quantity=(X, X)), reals), association='d')

metric_space = MetricSpace(X, d)
print(X, d, metric_space)

xn_func = Function(binding_quantity=(unpack(NaturalNumbers().generate), X), association='x')
x_star = Set(binding_quantity=(X, ), quantor=Quantor.EXISTS, association='x*', nested_depth=0)
convergent_sequence = ConvergentSequence(xn_func, x_star, metric_space)

cauchy_sequence = CauchySequence(xn_func, metric_space)
print(cauchy_sequence)

print(CompleteMetricSpace(metric_space))

f = Function(binding_quantity=(X, X), association='f')

print(Fixpoint(f, x_star))

contraction_f = Contraction(f, metric_space)
print(contraction_f.definition())

x0 = Set(binding_quantity=(X, ), association='x0', nested_depth=0)
# x(S(n)) = f(x(n))
n = Set(binding_quantity=(unpack(NaturalNumbers().generate), ), quantor=Quantor.FORALL, nested_depth=0, association='n')
Sn = SuccessorFunction(n).generate
xSn = Node(xn_func).insert_argument(Sn)
xn = Node(xn_func).insert_argument(n)
fxn = Node(f).insert_argument(xn)
sequence_definition = Statement(Relation.EQUAL, Statement(xSn), Statement(fxn))

print(Sn.argument_slots[0].edge_sequence[0].to_node.math_object.__repr__())
print(fxn.argument_slots[0].edge_sequence[0].to_node.argument_slots[0].edge_sequence[0].to_node.math_object.__repr__())

print('\n')

""" PROVE START """
trace_instance = ReplacementTrace()

# d(x(S(n)), x(n))
dxSnxn = metric_space.metric.insert_argument(xSn, xn)
sequence_definition = sequence_definition.create_shadow()
print(dxSnxn) # d(x(Succesor(n)), x(n))
#print(sequence_definition)
#print('\n')
ver1, trace_instance = next(dxSnxn.simplify_return_replacement(sequence_definition.child_left, sequence_definition.child_right, replacement_trace=trace_instance)) # d(f(x(Succesor(n))), x(Succesor(n)))
print(ver1)
#print('\n')
#print(sequence_definition)
sequence_definition = sequence_definition.create_shadow()
#print(sequence_definition)

dffxmfxm, trace_instance = next(ver1.simplify_return_replacement(sequence_definition.child_left, sequence_definition.child_right, replacement_trace=trace_instance))


#print('\n' * 5)
defi = contraction_f.definition()
#print(defi)
#print(dffxmfxm)
ver2, trace_instance = next(dffxmfxm.simplify_return_replacement(defi.child_left, defi.child_right, replacement_trace=trace_instance))
print(ver2)

print()
for s, t in trace_instance.global_node_replacements.items():
    print(f'{s}->{t}')

print()
for sub, parent in ver2.node_function.primitive_contains(ver1.node_function):
    print(sub)
    print(parent)
    for s, t in sub.get_mappings_dict_for_replacement(ver1.node_function)[0].items():
        print(f'{s}->{t}')
        for key in trace_instance.contains_trace(s):
            if key == t:
                print(f'Reduction: {key}->{trace_instance.node_replacements[key]}')

                reduced_argument_slots = []

                new_parent_builder = get_builder(parent)
                parent_builder_node = new_parent_builder.get_root_node()
                n_builder = new_parent_builder.add_node(n, 0)
                for i, argument_slot in enumerate(parent.argument_slots):
                    if not any(sub == edge.to_node for edge in argument_slot.edge_sequence):
                        continue
                    # Add cyclical edge to parent with weight n
                    cyclical_edge = new_parent_builder.add_edge(parent_builder_node, n_builder, parent_builder_node)
                    new_parent_builder.add_edge_to_slot(parent_builder_node, cyclical_edge, i, 0)


                new_parent = new_parent_builder.build()
                print(new_parent)



    print()


print('\n' * 20)
# d(xn+1, xn) < e
trace = ReplacementTrace()
epsilon = Set(binding_quantity=(unpack(Reals().generate), ), quantor=Quantor.DEFINE, nested_depth=0, association='e')
goal = Statement(Relation.LEQ, dxSnxn, to_statement(epsilon))
print(goal)

# a < b & b < c => a < c
a = to_statement(Set(binding_quantity=(unpack(Reals().generate), ), quantor=Quantor.FORALL, nested_depth=0))
b = to_statement(Set(binding_quantity=(unpack(Reals().generate), ), quantor=Quantor.FORALL, nested_depth=0))
c = to_statement(Set(binding_quantity=(unpack(Reals().generate), ), quantor=Quantor.FORALL, nested_depth=0))
transitiv_leq = Statement(LogicalOperation.IMPLIES, Statement(LogicalOperation.AND, Statement(Relation.LEQ, a, b), Statement(Relation.LEQ, b, c)), Statement(Relation.LEQ, a, c))


prover = Prover(statements=(sequence_definition.create_shadow(), transitiv_leq, defi), initial_state=goal, axioms=logical_axioms)
print(prover.prove(print_trace=True))


sequence_definition = sequence_definition.create_shadow()
modified, trace = next(goal.simplify_return_replacement(sequence_definition.child_left, sequence_definition.child_right, replacement_trace=trace))

sequence_definition = sequence_definition.create_shadow()
modified, trace = next(modified.simplify_return_replacement(sequence_definition.child_left, sequence_definition.child_right, replacement_trace=trace))
print(modified)

print(transitiv_leq)

modified, trace = list(transitiv_leq.simplify_return_replacement(modified, Statement(Bool.AMBIGUOUS), replacement_trace=trace))[2]
modified = modified.child_left # Would be done by reduction here
print(modified)

modified, trace = next(modified.simplify_return_replacement(defi, Statement(Bool.TRUE), replacement_trace=trace))
modified = modified.child_right
print(trace)
print(modified)

# TODO: Here the reduction step must take place d(xn, xn-1) <= lamda^n * d(x1, x0)
print('\n' * 15)
reduced = Statement(Relation.LEQ, dxSnxn, Statement(new_parent))
print(reduced)

# d(xm, xn)
m = Set(binding_quantity=(unpack(NaturalNumbers().generate), ), quantor=Quantor.FORALL, nested_depth=0, association='m')
xm = Node(xn_func).insert_argument(m)
dxmxn = metric_space.metric.insert_argument(xm, xn)
goal = Statement(Relation.LEQ, dxmxn, to_statement(epsilon))
print(goal)
# Apply transitivity of <=
transitiv_leq = transitiv_leq.create_shadow()
modified, trace = list(transitiv_leq.simplify_return_replacement(goal, Statement(Bool.AMBIGUOUS), replacement_trace=trace))[2]
modified = modified.child_left
print(modified)

# Triangular inequality
triangular_inequality = metric_space.definition().child_right
modified, trace = next(modified.simplify_return_replacement(triangular_inequality, Statement(Bool.TRUE), replacement_trace=trace))
modified = modified.child_right
print(modified)

# Monotony theorem: f monotone & xRf(z, _) & yRz => xRf(y, _)
# TODO: In real prove this would be more difficoult, as '+' must be proven to be monotone and '<=' must be replaced with a general relation R
# We only give c + d <= a & b <= c => b + d <= a
a = to_statement(Set(binding_quantity=(unpack(Reals().generate), ), nested_depth=0, quantor=Quantor.FORALL, association='a'))
b = to_statement(Set(binding_quantity=(unpack(Reals().generate), ), nested_depth=0, quantor=Quantor.FORALL, association='b'))
c = to_statement(Set(binding_quantity=(unpack(Reals().generate), ), nested_depth=0, quantor=Quantor.FORALL, association='c'))
d = to_statement(Set(binding_quantity=(unpack(Reals().generate), ), nested_depth=0, quantor=Quantor.FORALL, association='d'))
lhs = Statement(LogicalOperation.AND, Statement(Relation.LEQ, Statement(Add(c, d).generate), a), Statement(Relation.LEQ, b, c))
rhs = Statement(Relation.LEQ, Statement(Add(b, d).generate), a)
simple_monotone_theorem = Statement(LogicalOperation.IMPLIES, lhs, rhs)

modified, trace = list(simple_monotone_theorem.simplify_return_replacement(modified, Statement(Bool.AMBIGUOUS), replacement_trace=trace))[2]
modified = modified.child_left
print('Modified: ', modified)

# Use d(x, y) = d(y, x) (symetry)
symetry = metric_space.definition().child_left.child_right.create_shadow()
modified, trace = list(modified.simplify_return_replacement(symetry.child_left, symetry.child_right, replacement_trace=trace))[2]
print('Modified: ', modified)

# Use reduced-statement
reduced = reduced.create_shadow()
modified, trace = next(modified.simplify_return_replacement(reduced, Statement(Bool.TRUE), replacement_trace=trace))
modified = modified.child_right
print('Modified: ', modified)

prover2 = Prover(statements=(transitiv_leq.create_shadow(), triangular_inequality, simple_monotone_theorem, symetry, reduced.create_shadow()), initial_state=goal, axioms=logical_axioms)


# TODO: Here again the structrual asomorophy must be detected by the prover to define a series Sigma_{i=m}^n(lambda^i * d(x1, x0))
# Prove that this series converges would conclude the prove that the series converges (also using completenes)

# Now it has to be shown that x* (xn->x*) is a fixpoint of f
goal = Fixpoint(f, x_star).definition()

# Use d(x, y) = 0 <=> x = y
identity_condition = metric_space.definition().child_left.child_left.create_shadow()
modified, trace = next(identity_condition.simplify_return_replacement(goal, Statement(Bool.AMBIGUOUS), replacement_trace=trace))
modified = modified.child_left
print(modified)

# the next steps are rather trivial and follow the same patterns as earlier steps.
'''