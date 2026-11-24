from MObject import Set, Function, Quantor
from definitions.setTheory import *


# Define sets
A = Set(quantor=Quantor.FORALL)
B = Set(quantor=Quantor.FORALL)
C = Set(quantor=Quantor.FORALL)
empty_set, empty_set_condition = EmptySet()

statements = []

# A subsetq A
statements.append((Subsetq(A, A).definition(), []))

# A subsetq B and B subsetq C => A subsetq C
statements.append((Statement(LogicalOperation.IMPLIES,
                            Statement(LogicalOperation.AND, Subsetq(A, B).definition(), Subsetq(B, C).definition()),
                            Subsetq(A, C).definition()), []))

# A = B <=> (A subsetq B and B subsetq A)
statements.append((Statement(LogicalOperation.DOUBLEARROW,
                            SetEqual(A, B).definition(),
                            Statement(LogicalOperation.AND, Subsetq(A, B).definition(), Subsetq(B, A).definition())), []))

# A U A = A
AuA, condition = SetUnion(A, A).generate
statements.append((SetEqual(AuA, A).definition(), [condition]))

# A ∩ A = A
AnA, condition = SetIntersection(A, A).generate
statements.append((SetEqual(AnA, A).definition(), [condition]))

# A U empty = A
Aue, condition = SetUnion(A, empty_set).generate
statements.append((SetEqual(Aue, A).definition(), [condition, empty_set_condition]))

# M subsetq A => A ∩ M = M
M = Set(binding_quantity=(A, ))
lhs = Subsetq(M, A).definition()
AnM, condition = SetIntersection(A, M).generate
rhs = SetEqual(AnM, M).definition()
statements.append((Statement(LogicalOperation.IMPLIES, lhs, rhs), [condition]))

# A ∩ empty = empty
Ane, condition = SetIntersection(A, empty_set).generate
statements.append((SetEqual(Ane, empty_set).definition(), [condition, empty_set_condition]))

# A ∩ (B U C) = (A ∩ B) U (A ∩ C)
BuC, condition1 = SetUnion(B, C).generate
lhs, condition2 = SetIntersection(A, BuC).generate
AnB, condition3 = SetIntersection(A, B).generate
AnC, condition4 = SetIntersection(A, C).generate
rhs, condition5 = SetUnion(AnB, AnC).generate
statements.append((SetEqual(lhs, rhs).definition(), [condition1, condition2, condition3, condition4, condition5]))

# A ∩ (A U B) = A
AuB, condition1 = SetUnion(A, B).generate
lhs, condition2 = SetIntersection(A, AuB).generate
statements.append((SetEqual(lhs, A).definition(), [condition1, condition2]))

# A U (A ∩ B) = A
AuB, condition1 = SetIntersection(A, B).generate
lhs, condition2 = SetUnion(A, AuB).generate
statements.append((SetEqual(lhs, A).definition(), [condition1, condition2]))

# M U M^c = A (for ^c on A)
Mc, condition1 = SetCompliment(M, A).generate
lhs, condition2 = SetUnion(M, Mc).generate
statements.append((SetEqual(lhs, A), [condition1, condition2]))

# M ∩ Mc = empty (for ^c on A)
lhs, condition2 = SetIntersection(M, Mc).generate
statements.append((SetEqual(lhs, empty_set), [empty_set_condition, condition1, condition2]))

# (M U N)^c = M^c ∩ N^c (for ^c on A)
N = Set(binding_quantity=(A, ))
Nc, condition2 = SetCompliment(N, A).generate
MuN, condition3 = SetUnion(M, N).generate
lhs, condition4 = SetCompliment(MuN, A).generate
rhs, condition5 = SetIntersection(Mc, Nc).generate
statements.append((SetEqual(lhs, rhs), [condition1, condition2, condition3, condition4, condition5]))

# (M ∩ N)^c = M^c U N^c (for ^c on A)
MnN, condition3 = SetIntersection(M, N).generate
lhs, condition4 = SetCompliment(MnN, A).generate
rhs, condition5 = SetUnion(Mc, Nc).generate
statements.append((SetEqual(lhs, rhs), [condition1, condition2, condition3, condition4, condition5]))

# M^c^c = M (for ^c on A)
Mcc, condition2 = SetCompliment(Mc, A).generate
statements.append((SetEqual(Mcc, M), [condition1, condition2]))

# N \ M = N ∩ M^c (for ^c on A)
NdM, condition2 = SetDifference(N, M).generate
rhs, condition3 = SetIntersection(N, Mc).generate
statements.append((SetEqual(NdM, rhs).definition(), [condition1, condition2, condition3]))

# A \ B subsetq A
AdB, condition1 = SetDifference(A, B)
statements.append((Subsetq(AdB, A).definition(), [condition1]))

# (A \ B) ∩ B = empty
lhs, condition2 = SetIntersection(AdB, B).generate
statements.append((SetEqual(lhs, empty_set), [empty_set_condition, condition1, condition2]))

# A subsetq B <=> A U B = B
lhs = Subsetq(A, B).definition()
AuB, condition1 = SetUnion(A, B).generate
statements.append((Statement(LogicalOperation.DOUBLEARROW, lhs, SetEqual(AuB, B).definition()), [condition1]))

# A subsetq B <=> A ∩ B = A
AnB, condition1 = SetDifference(A, B).generate
statements.append((Statement(LogicalOperation.DOUBLEARROW, lhs, SetEqual(AnB, A).definition()), [condition1]))

# f[M U N] = f[M] U f[N], f:A->B
f = Node(Function(binding_quantity=(A, B)))
MuN, condition1 = SetUnion(M, N).generate
rhs = SetUnion(f(M), f(N))
statements.append((SetEqual(f(MuN), rhs).definition(), [condition1]))

# f[M ∩ N] subsetq f[A] ∩ f[B]
MnN, condition1 = SetIntersection(M, N).generate
rhs = SetIntersection(f(A), f(B))
statements.append((Subsetq(f(MnN), rhs).definition(), [condition1]))

# f[M] subsetq f[A] (given that M subsetq A)
statements.append((Subsetq(f(M), f(A)).definition(), []))

# f^-1[Q U R] = f^-1[Q] U f^-1[R] (given that Q, R subsetq B)
Q, R = Set(binding_quantity=(B, )), Set(binding_quantity=(B, ))
fiQ, condition1 = PreimageSet(Q, f).generate
fiR, condition2 = PreimageSet(R, f).generate
rhs, condition3 = SetUnion(fiQ, fiR).generate
QuR, condition4 = SetUnion(Q, R).generate
lhs, condition5 = PreimageSet(QuR, f).generate
statements.append((SetEqual(lhs, rhs).definition(), [condition1, condition2, condition3, condition4, condition5]))

# f^-1[Q ∩ R] = f^-1[Q] ∩ f^-1[R]
rhs, condition3 = SetUnion(fiQ, fiR).generate
QnR, condition4 = SetUnion(Q, R).generate
lhs, condition5 = PreimageSet(QnR, f).generate
statements.append((SetEqual(lhs, rhs).definition(), [condition1, condition2, condition3, condition4, condition5]))

# f^-1[B \ Q] = A \ f^-1[Q]
BdQ, condition2 = SetDifference(B, Q)
lhs, condition3 = PreimageSet(BdQ, f).generate
rhs, condition4 = SetDifference(A, fiQ).generate
statements.append((SetEqual(lhs, rhs).definition(), [condition1, condition2, condition3, condition4]))

