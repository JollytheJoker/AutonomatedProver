from CommonStatements import transitiv
from Knuth_Bendix_Algorithm import reducde_statement_modulo_directed_axioms
from Statement import LogicalOperation, Statement, Bool, MetaObject
from benchmark_proofs.logical import benchmark_statements
from Prover import Prover, update_relation
from definitions.NumberSystems import SuccessorFunction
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

# BanachFixpointTheorem
X = Set(association='X')
reals: Set = unpack(Reals().generate)
d = Function(binding_quantity=(Set(binding_quantity=(X, X)), reals), association='d')

metric_space = MetricSpace(X, d)
print(X, d, metric_space)

xn = Function(binding_quantity=(unpack(NaturalNumbers().generate), X), association='x')
x_star = Set(binding_quantity=(X, ), quantor=Quantor.EXISTS, association='x*', nested_depth=0)
convergent_sequence = ConvergentSequence(xn, x_star, metric_space)

cauchy_sequence = CauchySequence(xn, metric_space)
print(cauchy_sequence)

print(CompleteMetricSpace(metric_space))

f = Function(binding_quantity=(X, X), association='f')

print(Fixpoint(f, x_star))

contraction_f = Contraction(f, metric_space)
print(contraction_f.definition())

x0 = Set(binding_quantity=(X, ), association='x0', nested_depth=0)
# x(S(n)) = f(x(n))
n = Set(binding_quantity=(unpack(NaturalNumbers().generate), ), quantor=Quantor.FORALL, nested_depth=0)
Sn = SuccessorFunction(n).generate
xSn = Node(xn).insert_argument(Sn)
xn = Node(xn).insert_argument(n)
fxn = Node(f).insert_argument(xn)
sequence_definition = Statement(Relation.EQUAL, Statement(xSn), Statement(fxn))

print('\n')
print(Sn.argument_slots[0].edge_sequence[0].to_node.math_object.__repr__())
print(fxn.argument_slots[0].edge_sequence[0].to_node.argument_slots[0].edge_sequence[0].to_node.math_object.__repr__())


""" PROVE START """
# d(x(S(n)), x(n))
dxSnxn = metric_space.metric.insert_argument(xSn, xn)
sequence_definition = sequence_definition.create_shadow()
print(dxSnxn) # d(x(Succesor(n)), x(n))
print(sequence_definition)
print('\n')
ver1 = next(dxSnxn.simplify(sequence_definition.child_left, sequence_definition.child_right)) # d(f(x(Succesor(n))), x(Succesor(n)))
print('Gave: ', ver1)
print('\n')
print(sequence_definition)
sequence_definition = sequence_definition.create_shadow()
print(sequence_definition)

dffxmfxm = next(ver1.simplify(sequence_definition.child_left, sequence_definition.child_right))


print('\n' * 5)
defi = contraction_f.definition()
print(defi)
print(dffxmfxm)
ver2 = next(dffxmfxm.simplify(defi.child_left, defi.child_right))
print(ver2)



