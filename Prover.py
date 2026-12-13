import copy
from copy import replace
from typing import List, Tuple, Set, Union, Generator

from ExpressionTree import Node
from Knuth_Bendix_Algorithm import reducde_statement_modulo_directed_axioms, \
    reducde_statement_modulo_directed_axioms_return_replacement
from Statement import Statement, Relation, LogicalOperation, Bool, canonicalize_ac, kbo_compare, MetaObject, \
    OPERATION_PROPERTIES, generate_ac_invariants, create_shadow_version, OperationProperties, ReplacementTrace
from collections import deque
from CommonStatements import DEFINITIONS, logical_axioms, ambiguous_reduction


class Prove:
    def __init__(self, initial_state: Union[Statement, None] = None):
        self.current_statement: Union[Statement, None] = initial_state
        self.transformations: List[Statement] = []
        self.state_log: List[Statement] = [initial_state]
        # When in the proof there is a statement that gets replaced with true, as it is valid, we add it to the proven statements list, to also be used in the future of the proof
        self._proven_statements: List[Statement] = []

    def push(self, new_state: Statement, transformation: Statement):
        """ Pushes the next state and transformation information into object """
        self.current_statement = new_state
        self.state_log.append(new_state)
        self.transformations.append(transformation)

    def add_proven_statement(self, statement):
        self._proven_statements.append(statement)

    def get_proven_statements(self) -> Set[Statement]:
        return set(self._proven_statements)

    def __hash__(self):
        """ Since a proves history isn't important for the prover, we only have to hash the current state """
        return self.current_statement.nameless_hash

    def __repr__(self):
        prove_str = f'Initial State: {self.state_log[0]}'
        for updated_state, transformation in zip(self.state_log[1:], self.transformations):
            prove_str += f'\n{updated_state} (Using: {transformation})'
        return prove_str


class Prover:
    def __init__(self, statements: Tuple[Statement, ...] = (), initial_state: Statement | None = None, definitions: List[Tuple[Statement, Statement]] = None, axioms: List[Tuple[Statement, Statement]] = None):
        self.statements: Tuple[Statement, ...] = statements
        self.goal_statement: Statement | None = logical_reduction(initial_state) # reducde_statement_modulo_directed_axioms(initial_state, (axioms if axioms else []) + ambiguous_reduction)
        self.definitions: List[Tuple[Statement, Statement]] = definitions if definitions else []
        self.axioms = axioms if axioms else []

    def prove(self, print_trace: bool = False) -> Tuple[Union[Prove, None], ...]:
        """ Runs search algorithm on state space to find prove for the goal statement """
        # Create sub-proof tasks on logical operations
        def find_substatements(sub_statement: Statement) -> List[Statement]:
            # TODO: What if an object is dependent over logical operator (exists x in R: x = 0 and x = 1 is false, but exsits x = 0 in R and exists x = 1 in R is true)
            if isinstance(sub_statement.node_function, LogicalOperation) and not (sub_statement.node_function == LogicalOperation.IMPLIES or sub_statement.node_function == LogicalOperation.IMPLIEDBY):
                return find_substatements(sub_statement.child_left) + find_substatements(sub_statement.child_right)

            return [sub_statement]

        '''if isinstance(self.goal_statement.node_function, LogicalOperation) and not (self.goal_statement.node_function == LogicalOperation.IMPLIES or self.goal_statement.node_function == LogicalOperation.IMPLIEDBY):
            sub_statements = find_substatements(self.goal_statement)

            proves = []
            for sub in sub_statements:
                sub_statement_prover = Prover(self.statements, sub)

                if not sub_statement_prover.prove():
                    return ()
                proves.append(sub_statement_prover)

            return tuple(proves)'''

        # Self has non-logical operation as node_function (or implies)
        # TODO: Implement Defintion unfolding
        queue = deque([Prove(self.goal_statement)])
        visited: Set[Prove] = {Prove(self.goal_statement)}
        depth = 1

        while queue:
            state = queue.popleft()
            if print_trace: print("-" * 15 + f" {state.current_statement} " + "-" * 15)

            # If the state is true, then we have finished the proof
            if state.current_statement == Statement(Bool.TRUE):
                return (state, )

            for _statement in list(set(self.statements) - set(state.transformations) | set(state.get_proven_statements())):
                statement = _statement.create_shadow()
                if print_trace: print("-" * 5 + f" {statement} " + "-" * 5)
                # Update statespace
                # Option 1: simplify state with statement
                for new_statement, tmp_trace in state.current_statement.simplify_return_replacement(statement, Statement(Bool.TRUE), allow_non_injective_mappings=False, allow_bool_val_replacement=2, allow_self_node_size_increase=True):
                    print(f'Option 1: {new_statement}')

                    new_statement = canonicalize_ac(new_statement)
                    #new_statement = reducde_statement_modulo_directed_axioms(new_statement, self.axioms + ambiguous_reduction)
                    new_statement = logical_reduction(new_statement)

                    if any(leave_node == Statement(Bool.AMBIGUOUS) for leave_node in new_statement.get_leave_nodes()):
                        continue

                    new_state = copy.deepcopy(state)
                    # Since we have replaced the statement with T (as it is true) we will add this to the on the way proven statements
                    # Reconstruct statement
                    newly_proven = statement.combined_replace(tmp_trace.statement_replacement_as_list(), tmp_trace.node_replacement_as_list())
                    if print_trace:
                        print(f"Newly proven statement: {newly_proven}")
                    new_state.add_proven_statement(newly_proven)

                    new_state.push(new_statement, statement)

                    if new_statement == Statement(Bool.TRUE):
                        return (new_state, )

                    if new_state not in visited:
                        if print_trace: print(f"Add (Option 1): {new_statement}, using {statement}")
                        queue.append(new_state)
                        visited.add(new_state)

                # Option 2: simplify statement with state
                for new_statement in statement.simplify(state.current_statement, Statement(Bool.AMBIGUOUS), allow_non_injective_mappings=False, allow_bool_val_replacement=1, allow_self_node_size_increase=True):
                    new_statement = canonicalize_ac(new_statement)
                    #new_statement = reducde_statement_modulo_directed_axioms(new_statement, self.axioms + ambiguous_reduction)
                    new_statement = logical_reduction(new_statement)

                    if any(leave_node == Statement(Bool.AMBIGUOUS) for leave_node in new_statement.get_leave_nodes()):
                        continue

                    new_state = copy.deepcopy(state)
                    new_state.push(new_statement, statement)

                    if new_statement == Statement(Bool.TRUE):
                        return (new_state, )

                    if new_state not in visited:
                        if print_trace: print(f"Add (Option 2): {new_statement}, using ({statement})")
                        queue.append(new_state)
                        visited.add(new_state)

                # If statement hat '=' operator, we want to try to replace the left with right and vise versa
                if statement.node_function is Relation.EQUAL:
                    if print_trace: print(f'Try {statement.child_left}->{statement.child_right}')
                    for new_statement, _ in replace_all_recursion_less(state.current_statement, statement.child_left, statement.child_right):
                        new_state = copy.deepcopy(state)
                        new_state.push(new_statement, statement)

                        if new_statement == Statement(Bool.TRUE):
                            return (new_state,)

                        if new_state not in visited:
                            if print_trace: print(f"Add (L -> R): {new_statement}, using ({statement})")
                            queue.append(new_state)
                            visited.add(new_state)

                    if print_trace: print(f'Try {statement.child_right}->{statement.child_left}')
                    for new_statement, _ in replace_all_recursion_less(state.current_statement, statement.child_right, statement.child_left):
                        new_state = copy.deepcopy(state)
                        new_state.push(new_statement, statement)

                        if new_statement == Statement(Bool.TRUE):
                            return (new_state,)

                        if new_state not in visited:
                            if print_trace: print(f"Add (R -> L): {new_statement}, using ({statement})")
                            queue.append(new_state)
                            visited.add(new_state)


        unfolded_statements = []
        for statement in self.statements:
            unfolded_statements.append(statement.unfold())
        new_goal = self.goal_statement.unfold()
        if new_goal != self.goal_statement and tuple(unfolded_statements) != self.statements:
            new_prover = Prover(statements=tuple(unfolded_statements), initial_state=new_goal, definitions=self.definitions, axioms=self.axioms)
            res = new_prover.prove(print_trace=print_trace)
            if res[0] is not None:
                return res

        # Use definition unfolding
        if print_trace: print("Try definition unfolding, ", len(self.definitions))
        for s, t in self.definitions:
            _s, _t = create_shadow_version(s, t)
            for _new_goal in self.goal_statement.simplify(_s, _t, allow_self_node_size_increase=False):
                new_goal = canonicalize_ac(_new_goal)
                new_goal = reducde_statement_modulo_directed_axioms(new_goal, self.axioms + ambiguous_reduction)

                if new_goal != self.goal_statement:
                    if print_trace: print(f"Simplified {self.goal_statement} to {_new_goal}")
                    if print_trace: print(f"Reduced: {new_goal}")
                    new_prover = Prover(statements=self.statements, initial_state=new_goal, definitions=self.definitions, axioms=self.axioms)
                    res = new_prover.prove(print_trace=print_trace)
                    if res[0] is not None:
                        return res

        return (None, )


def replace_all_recursion_less(target_statement: Statement, s_statement: Statement, t_statement: Statement, trace: ReplacementTrace = None) -> Generator[Tuple[Statement, ReplacementTrace]]:
    """
    This function will yield all results of a simplification for the target_statement using s_statement = t_statement
    It will recursively apply the simplification. It detects recursion (e.g. if y=f(x), an erro might be f(f(...f(x)))
    This will be achieved by tracing the replacements, as soon as a by simplification created object gets replaced
    again there is a reccursion and the simplificaiton on that branch will terminate.

    target_statement: The statement on that the simplification should be performed on
    s_statement: The source statement that builds the basis for the replacement
    t_statement: The s_statement can be identified with the s_statement (also under replacements)
    """
    if trace is None:
        trace = ReplacementTrace()
    queue = deque([(target_statement, trace)])
    visited = {target_statement.nameless_hash}

    while queue:
        statement, trace = queue.pop()

        s_shadow, t_shadow = create_shadow_version(s_statement, t_statement)
        for (res, updated_trace) in statement.simplify_return_replacement(s_shadow, t_shadow, allow_non_injective_mappings=False, allow_bool_val_replacement=2, allow_self_node_size_increase=True, replacement_trace=trace.copy()):
            # If there is any key in the replacement dicts, such that it is part of a value graph, we terminate
            if any(node in updated_trace.node_replacements.keys() for value in updated_trace.node_replacements.values() for node in value.get_all_nodes()):
                continue
            if any(node in updated_trace.statement_replacements.keys() for value in updated_trace.statement_replacements.values() for node in value.get_nodes()):
                continue

            # Reduce under logical axioms and AC
            res = canonicalize_ac(res)
            res = logical_reduction(res)

            queue.append((res, updated_trace))
            visited.add(res.nameless_hash)
            yield res, updated_trace


def update_relation(input_statement: Statement, to_relation: Relation) -> Statement:
    """ Tries to update statements relation to given relation according to relation hierarchy """
    # TODO
    return input_statement


def find_implicit_simplifications_from_axiom_definition(definition_obj: Statement, definition_expr: Statement, axiom_obj: Statement, axiom_simplification: Statement) -> Generator[Union[Statement, None]]:
    """
    Uses the given axiom to replace things in given definition to find implicit simplification on definition.
    E.g. P | F = P is not axiomatically defined but can be found by this function.
    definition_obj : the object that go defined (e.g. P | Q)
    definition_expr : the objects definition (e.g. (P xor Q) xor (P and Q))
    axiom_obj : the axiom object that can be written differently (e.g. P xor F)
    axiom_simplification : the following simplification for the axiom_obj (e.g. P)
    """
    # Here we also use the not-canonical version of the axiom for replacements
    for invariant in generate_ac_invariants(axiom_obj):
        # Try to use Axiom to simplify definition_expr
        for axiom_replaced_version, replacement_trace_tmp in definition_expr.simplify_return_replacement(invariant, axiom_simplification, allow_bool_val_replacement=True):
            # We don't want to identify the entire axiom with just one metaobject, this would be redundant
            replacement_list_tmp = [(s, t) for s, t in replacement_trace_tmp.statement_replacements]
            if any(isinstance(s.node_function, MetaObject) and t == invariant for s, t in replacement_list_tmp):
                continue

            # Replace definition obj accordingly
            original_replaced = definition_obj.replace_with_list(replacement_list_tmp)

            # Simplify over other axioms (here we can't replace metaobjects with boolean values)
            final_version, replacement_trace = reducde_statement_modulo_directed_axioms_return_replacement(axiom_replaced_version, logical_axioms)

            # Apply replacement to other for as long as it changes
            original_replaced = original_replaced.strong_replace_with_list([(s, t) for s, t in replacement_trace.statement_replacements])

            # Repeat reduction phase on original
            original_replaced, replacement_trace = reducde_statement_modulo_directed_axioms_return_replacement(original_replaced, logical_axioms)
            final_version = final_version.strong_replace_with_list([(s, t) for s, t in replacement_trace.statement_replacements])

            # Canonicalize
            original_replaced = original_replaced.canonical
            final_version = final_version.canonical

            # Check kbo weights
            if kbo_compare(original_replaced, final_version) > 0:
                yield original_replaced, final_version


def find_implicit_simplifications_from_axioms_definitions(definitions: List[Tuple[Statement, Statement]], axioms: List[Tuple[Statement, Statement]]) -> List[Tuple[Statement, Statement]]:
    implicit_axioms = []
    mapped_s = set()
    for i in range(len(definitions)):
        # Check for operation properties
        operation = definitions[i][0]
        definition = definitions[i][1]

        # Commutativity
        commutative = False

        original = definition.canonical
        switched = definition.replace_with_list([
            (operation.child_left, operation.child_right),
            (operation.child_right, operation.child_left),
            (operation.child_left.negation, operation.child_right.negation),
            (operation.child_right.negation, operation.child_left.negation)
        ])
        switched = switched.canonical

        if switched == original:
            print(f"{operation} is commutative")
            commutative = True

        # Associativity
        associative = False
        '''parent_operation, parent_definition = create_shadow_version(operation, definition)
        child_node, child_definition = create_shadow_version(operation, definition)

        # Version 1 (child_node in left of parent)
        version1 = parent_definition.replace_with_list([
            (parent_operation.child_left, child_definition),
            (parent_operation.child_left.negation, child_definition.negation)
        ])
        version1 = version1

        # Version 2 (lots of substitutions)
        version2_child = child_definition.replace_with_list([
            (child_node.child_left, child_node.child_right),
            (child_node.child_right, parent_operation.child_right),
            (child_node.child_left.negation, child_node.child_right.negation),
            (child_node.child_right.negation, parent_operation.child_right.negation)
        ])
        version2_child = version2_child

        version2 = parent_definition.replace_with_list([
            (parent_operation.child_left, child_node.child_left),
            (parent_operation.child_right, version2_child),
            (parent_operation.child_left.negation, child_node.child_left.negation),
            (parent_operation.child_right.negation, version2_child.negation)
        ])
        version2 = version2

        print()
        print("Parent_operation: ", parent_operation)
        print("child_node: ", child_node)
        print("Version 1: ", version1)
        print(parent_operation.replace_with_list([
            (parent_operation.child_left, child_node),
            (parent_operation.child_left.negation, child_node.negation)
        ]).canonical)
        print("Version 2: ", version2)
        child2 = child_node.replace_with_list([
            (child_node.child_left, child_node.child_right),
            (child_node.child_right, parent_operation.child_right),
            (child_node.child_left.negation, child_node.child_right.negation),
            (child_node.child_right.negation, parent_operation.child_right.negation)
        ])
        print(parent_operation.replace_with_list([
            (parent_operation.child_left, child_node.child_left),
            (parent_operation.child_right, child2),
            (parent_operation.child_left.negation, child_node.child_left.negation),
            (parent_operation.child_right.negation, child2.negation)
        ]).canonical)'''

        OPERATION_PROPERTIES[operation.node_function] = OperationProperties(associative=associative,
                                                                            commutative=commutative)

        for j in range(len(axioms)):
            shadow_def = create_shadow_version(definitions[i][0], definitions[i][1])
            shadow_ax = create_shadow_version(axioms[j][0], axioms[j][1])

            for s, t in find_implicit_simplifications_from_axiom_definition(shadow_def[0], shadow_def[1], shadow_ax[0], shadow_ax[1]):
                if s.nameless_hash not in mapped_s:
                    mapped_s.add(s.nameless_hash)
                    implicit_axioms.append((s, t))

    return implicit_axioms


def logical_reduction(statement: Statement):
    """ Reduces a statement using logical rules """
    # TODO: Implement further
    if statement.node_function is LogicalOperation.AND:
        if statement.child_left is not None and statement.child_left == Statement(Bool.TRUE):
            if statement.child_right:
                return logical_reduction(statement.child_right)
            return Statement(Bool.TRUE)

        if statement.child_right is not None and statement.child_right == Statement(Bool.TRUE):
            if statement.child_left:
                return logical_reduction(statement.child_left)
            return Statement(Bool.TRUE)

    if statement.node_function is LogicalOperation.IMPLIES:
        if statement.child_right is not None and statement.child_right == Statement(Bool.AMBIGUOUS):
            if statement.child_left:
                return logical_reduction(statement.child_left)
            return Statement(Bool.TRUE)

    if statement.child_left:
        new_child_left = logical_reduction(statement.child_left)
    else:
        new_child_left = statement.child_left
    if statement.child_right:
        new_child_right = logical_reduction(statement.child_right)
    else:
        new_child_right = statement.child_right

    return Statement(statement.node_function, child_left=new_child_left, child_right=new_child_right)


def extract_recursive_structual_equality(lhs, rhs):
    pass