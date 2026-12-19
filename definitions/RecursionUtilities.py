from definitions.properties import Property, instance_check_and_exception_raise, to_statement
from MObjects import Set, Function


class BinaryOperation(Property):
    def __init__(self, operation):
        """ operation: AxA -> A """
        instance_check_and_exception_raise(operation, Function)
        self.operation = to_statement(operation)

        unpacked_operation = unpack(operation)
        if len(unpacked_operation.domain.binding_quantity) != 2:
            raise Exception(f'Operation {operation} is not binary')

        unpacked_operation = unpack(operation)
        A = unpacked_operation.codomain
        if not unpacked_operation.domain.binding_quantity[0] == A or not unpacked_operation.domain.binding_quantity[
                                                                             1] == A:
            raise Exception(
                f"Operation {operation} is not an operation, because of false mapping {unpacked_operation.domain.binding_quantity[0]}x{unpacked_operation.domain.binding_quantity[1]} -> {A}")

    def __str__(self):
        return f'BinaryOperation({self.operation})'

    @staticmethode
    def definition(self) -> Statement:
        """ Always true if __init__ was passed """
        return Statement(Boolean.TRUE)

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """ f: AxA->A """
        A = Set()
        return (Function(binding_quantity=(Set(binding_quantity=(A, A)), A)),)


class Associative(Property):
    def __init__(self, operation, input_set):
        """
        operation: Either binary operation or function-like object
        input_set: any subset of operation's domain (input_set x input_set)"""
        if isinstance(operation, BinaryOperation):
            self.operation = operation
        else:
            self.operation = BinaryOperation(operation)

        instance_check_and_exception_raise(input_set, Set)
        self.input_set = to_statement(input_set)
        if not unpack(input_set).subset_of(unpack(self.operation.operation).comain):
            raise Exception(f'Input set {input_set} is not a subset of operation space')

    def __str__(self):
        return f'Associative({self.operation})'

    def definition(self) -> Statement:
        """ An operation is associative if a * b = b * a """
        a, b = Set(binding_quantity=(unpack(self.input_set),), nested_depth=0, quantor=Quantor.FORALL), Set(
            binding_quantity=(unpack(self.input_set),), nested_depth=0, quantor=Quantor.FORALL)
        a_b = self.operation.operation.insert_arguments(a, b)
        b_a = self.operation.operation.insert_arguments(b, a)
        return Statemenet(Relation.EQUAL, to_statement(a_b), to_statement(b_a))

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """ f: AxA->A """
        A = Set()
        return (Function(binding_quantity=(Set(binding_quantity=(A, A)), A)),)


class Monoid(Property):
    """ A monoid is a set M with an associative operation AxA->A and neutral element e"""

    def __init__(self, M, operation, neutral_element):
        """
        M: Any Set
        operation: either function or binary_operation (MxM->M)
        neutral_element: element of M
        """
        instance_check_and_exception_raise(M, Set)
        self.M = to_statement(M)

        if isinstance(operation, BinaryOperation):
            self.operation = operation
        else:
            self.operation = BinaryOperation(operation)

        instance_check_and_exception_raise(neutral_element, Set)
        self.neutral_element = to_statement(neutral_element)

        if not unpack(neutral_element).binding_quantity.subset_of(unpack(M)) or not unpack(neutral_element).variable:
            raise Exception(f"Neutral element {neutral_element} is not an element of {M}")

    def __str__(self):
        return f'Monoid({self.M}, {self.operation}, {self.neutral_element})'

    def definition(self) -> Statement:
        """ Associative & neutral element (a * e = a) """
        associative = Associative(self.operation, self.M)
        a = Set(binding_quantity=(unpack(self.M),), nested_depth=0, quantor=Quantor.FORALL)
        a_e = self.operation.insert_argument(a, reduce(self.neutral_element))
        neutral_element = Statement(Relation.EQUAL, to_statement(a_e), to_statement(a))
        return Statement(LogicalOperation.AND, associative.definition(), neutral_element)

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        A (Set)
        f: AxA->A
        e element of A
        """
        A = Set()
        e = Set(binding_quantity=(A,), nested_depth=0)
        return A, Function(binding_quantity=(Set(binding_quantity=(A, A)), A)), e


class MonoidalFold(OperationDefinitionGenerator):
    """ We use monoidal fold objects to implement recursion abstractly by generating a sequence x_n+1 = xn * f(i) """

    def __init__(self, x, y, z, u, v=None, w=None):
        """
        x: function: ℕ -> A
        y: Start index in ℕ
        z: End index in ℕ
        u: Either Monoid or Set (A)
        v: Either None   or binary operation or f:AxA -> A
        w: Either None   or neutral_element in A
        """
        instance_check_and_exception_raise(x, Function)
        self.function = to_statement(x)
        if not unpack(x).domain.subset_of(unpack(NaturalNumbers().generate)) or not unpack(x).codomain.subset_of(
                unpack(self.monoid.M)):
            raise Exception(f'Application function {x} does not map from ℕ to {self.monoid.M}')

        instance_check_and_exception_raise(y, Set)
        self.start_val = to_statement(y)
        if not unpack(y).binding_quantity[0].subset_of(unpack(NaturalNumbers().generate)) or not unpack(y).variable:
            raise Exception(f'Start value {y} is not a natural number')
        # TODO: Add v<w requirement
        instance_check_and_exception_raise(z, Set)
        self.end_val = to_statement(z)
        if not unpack(z).binding_quantity[0].subset_of(unpack(NaturalNumbers().generate)) or not unpack(z).variable:
            raise Exception(f'Start value {z} is not a natural number')

        if isinstance(u, Monoid):
            self.monoid = u
        else:
            self.monoid = Monoid(u, v, w)

    def __str__(self):
        return f"MonoidalFold({self.monoid.operation}, {self.function}, {self.start_val}, {self.end_val})"

    @cached_property
    def operation(self) -> Function:
        """ Returns the 'monoid_fold' operation """
        id_tuple = (type(self), (self.monoid.M, self.monoid.operation, self.monoid.neutral_element, self.function, self.start_val, self.end_val))
        try:
            return _OPERATION_DEFINITIONS[id_tuple]
        except KeyError:
            nat = unpack(NaturalNumbers().generate)
            # Input will be monoid operator, function, start val, end val
            input_binding = (get_codomain(self.monoid.operation), get_codomain(self.function), nat, nat)
            monoidal_fold_function = Function(binding_quantity=(Set(binding_quantity=input_binding), get_codomain(self.monoid.operation)), association='monoidal_fold', desired_input_types=(Function, Function, Set, Set))
            _OPERATION_DEFINITIONS[id_tuple] = monoidal_fold_function
            return monoidal_fold_function

    @cached_property
    def generate(self) -> Node:
        """ x_{start_val}=f(start_value), xn+1=xn * f(n+1), res: x_end_val; Note: Starting with the neutral_element would be formally correct """
        res = Node(self.operation).inset_argument(reduce(self.monoid.operation), reduce(self.function), unpack(self.start_val), unpack(self.end_val))

        # Now add global conditions
        nat = unpack(NaturalNumbers().generate)
        sequence_function = Function(binding_quantity=(nat, get_codomain(self.monoid.operation)))

        # Initial value
        x_start = Node(sequence_function).inser_argument(reduce(self.start_val))
        f_start = reduce(self.function).insert_argument(reduce(self.start_val))
        NODE_DEFINITIONS[x_start] = to_statement(f_start)

        # Recursive definition
        n = Set(binding_quantity=(nat, ), nested_depth=0, quantor=Quantor.FORALL)
        x_n = Node(sequence_function).insert_argument(n)
        x_next = Node(sequence_function).insert_argument(SuccessorFunction(n).generate)
        f_next = reduce(self.function).insert_argument(SuccessorFunction(n).generate)
        x_next_def = reduce(self.monoid.operation).insert_argument(x_n, f_next)
        NODE_DEFINITIONS[x_next] = to_statement(x_next_def)

        # Res = x_end_val
        NODE_DEFINITIONS[res] = to_statement(Node(sequence_function).insert_argument(reduce(self.end_val)))

        return res

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        Monoid_example (A, *, e)
        function: N->A
        a: Nat
        b: Nat
        """
        A, op, e = Monoid.get_example_input()
        function = Function(binding_quantity=(unpack(NaturalNumbers().generate), A))
        a, b = Set(binding_quantity=(unpack(NaturalNumbers().generate),)), Set(
            binding_quantity=(unpack(NaturalNumbers().generate),))
        return A, op, e, function, a, b


class GeneralizedFold(OperationDefinitionGenerator):
    """ Generalized fold object """

    def __init__(self, A, B, g, f, start_val, end_val):
        """
        A: Set
        B: Set
        g: AxB->A (acts as operation)
        f: N->B
        a: start_val
        b: end_val
        """
        instance_check_and_exception_raise(A, Set)
        self.A = to_statement(A)

        instance_check_and_exception_raise(B, Set)
        self.B = to_statement(B)

        instance_check_and_exception_raise(g, Function)
        self.g_operation = to_statement(g)
        g_codomain = unpack(g).codomain
        g_domain1 = unpack(g).domain.binding_quantity[0]
        g_domain2 = unpack(g).domain.binding_quantity[1]
        if not g_codomain.subset_of(g_domain1) or not g_domain1.subset_of(unpack(A)) or not g_domain2.subset_of(
                unpack(B)):
            raise Exception(f'Operation-like function {g} does not meet requirement of {A}x{B}->{A}')

        instance_check_and_exception_raise(f, Function)
        self.function = to_statement(f)
        if not unpack(f).domain.subset_of(unpack(NaturalNumbers().generate)) or not unpack(f).codomain.subset_of(
                unpack(B)):
            raise Exception(f'Application function {f} does not map from ℕ to {unpack(B)}')

        instance_check_and_exception_raise(start_val, Set)
        self.start_val = to_statement(start_val)
        if not unpack(start_val).binding_quantity[0].subset_of(unpack(NaturalNumbers().generate)) or not unpack(
                start_val).variable:
            raise Exception(f'Start value {start_val} is not a natural number')
        # TODO: Add v<w requirement
        instance_check_and_exception_raise(end_val, Set)
        self.end_val = to_statement(end_val)
        if not unpack(end_val).binding_quantity[0].subset_of(unpack(NaturalNumbers().generate)) or not unpack(
                end_val).variable:
            raise Exception(f'Start value {end_val} is not a natural number')

    def __str__(self):
        return f"GeneralizedFold({self.g_operation}, {self.function}, {self.start_val}, {self.end_val})"

    @cached_property
    def operation(self) -> Function:
        """ Returns the 'monoid_fold' operation """
        id_tuple = (type(self), (self.g_operation, self.function, self.start_val, self.end_val))
        try:
            return _OPERATION_DEFINITIONS[id_tuple]
        except KeyError:
            nat = unpack(NaturalNumbers().generate)
            # Input will be monoid operator, function, start val, end val
            input_binding = (get_codomain(self.g_operation), get_codomain(self.function), nat, nat)
            general_fold_function = Function(binding_quantity=(Set(binding_quantity=input_binding), get_codomain(self.g_operation)), association='generalized_fold', desired_input_types=(Function, Function, Set, Set))
            _OPERATION_DEFINITIONS[id_tuple] = general_fold_function
            return general_fold_function

    @cached_property
    def generate(self) -> Node:
        """ x_{start_val}=f(start_value), xn+1=g(xn, f(n+1)), res: x_end_val; Note: Starting with the neutral_element would be formally correct """
        res = Node(self.operation).inset_argument(reduce(self.g_operation), reduce(self.function),
                                                  unpack(self.start_val), unpack(self.end_val))

        # Now add global conditions
        nat = unpack(NaturalNumbers().generate)
        sequence_function = Function(binding_quantity=(nat, get_codomain(self.g_operation)))

        # Initial value
        x_start = Node(sequence_function).inser_argument(reduce(self.start_val))
        f_start = reduce(self.function).insert_argument(reduce(self.start_val))
        NODE_DEFINITIONS[x_start] = to_statement(f_start)

        # Recursive definition
        n = Set(binding_quantity=(nat,), nested_depth=0, quantor=Quantor.FORALL)
        x_n = Node(sequence_function).insert_argument(n)
        x_next = Node(sequence_function).insert_argument(SuccessorFunction(n).generate)
        f_next = reduce(self.function).insert_argument(SuccessorFunction(n).generate)
        x_next_def = reduce(self.g_operation).insert_argument(x_n, f_next)
        NODE_DEFINITIONS[x_next] = to_statement(x_next_def)

        # Res = x_end_val
        NODE_DEFINITIONS[res] = to_statement(Node(sequence_function).insert_argument(reduce(self.end_val)))

        return res

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        A: Set
        B: Set
        g: AxB->A
        f: N->B
        a: nat
        b: nat
        """
        A, B = Set(), Set()
        g = Function(binding_quantity=(Set(binding_quantity=(A, B)), A))
        f = Function(binding_quantity=(unpack(NaturalNumbers().generate), B))
        a, b = Set(binding_quantity=(unpack(NaturalNumbers().generate),)), Set(
            binding_quantity=(unpack(NaturalNumbers().generate),))
        return A, B, g, f, a, b


# Sage parser
def parse_to_sage(object: Union[Statement, Node, Object], visited=None):
    """ This function will try to pass a given object into an algebraic form and sage object """
    from sage.all import *
    import operator

    if visited is None:
        visited = set()

    if isinstance(object, Statement):
        if not isinstance(object.node_function, Node):
            raise Exception(f'{object} can not be parsed')
        return parse_to_sage(object.node_function)
    if isinstance(object, Object):
        # Note: The parse_to_sage methode is expected to be originally called using a node or statement
        if isinstance(object, Function):
            raise Exception("Can't have operation as leave node of graph for it to be algebraic")

        if not object.subset_of(unpack(Reals().generate)) or not object.variable:
            raise Exception(f"There is an object {object} that can't be parsed, since it is not a real num")

        # TODO: Find representation of real numbers as number
        try:
            return sage.SR(float(node.association))
        except Exception:
            return sage.var(node.association)

    if not isinstance(object, Node):
        raise Exception("Unexpected Type")

    if object.leave_node:
        return parse_to_sage(object.math_object)

    OPERATIONS = {'+': operator.add,
                  '-': operator.sub,
                  '⋅': operator.mul,
                  '/': operator.truediv,
                  '^': operator.pow,
                  }

    # Parse math_object association into an operation
    operation = OPERATIONS[object.math_object.association]

    for argument_slot in object.argument_slots:
        for edge in argument_slot.edge_sequence:
            if edge.cyclical:
                if not isinstance(edge.weight, int):
                    # TODO: What if node value was set to be constant and just happens to also be edge weight?
                    raise Exception(f'Edge weight is not constant')

                # Traverse cycle
                def traverse(node_stack: List[Node]):
                    if not node_stack:
                        return

                    node = node_stack.pop(0)
                    node_operation = OPERATIONS[node]
                    for arg_slot in node.argument_slots:
                        for e in arg_slot.edge_sequence:
                            pass # TODO: Refine this definition

                parent_node = edge.parent_node
                edge.get_cycle()[1:]

            else:



# SPECIAL CASE FOLDING
class Sum(MonoidalFold):
    def __init__(self, function, start_val, end_val):
        super().__init__(Monoid(NaturalNumbers().generate, Add().operation, Zero().generate), function, start_val,
                         end_val)

    def __str__(self):
        return r'Σ_{i=' + str(self.start_val) + r'}^' + f'str(self.end_val)({self.function}(i))'

    def get_explicit_definition(self):
        """ This function will try to get the explicit form of the sum using """

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        function: f: N->R
        a: nat
        b: nat
        """
        function = Function(binding_quantity=(unpack(NaturalNumbers().generate), unpack(Reals().generate)))
        a, b = Set(binding_quantity=(unpack(NaturalNumbers().generate),)), Set(
            binding_quantity=(unpack(NaturalNumbers().generate),))
        return function, a, b


class Product(MonoidalFold):
    def __init__(self, function, start_val, end_val):
        super().__init__(Monoid(NaturalNumbers().generate, Multiply().operation, One().generate), function, start_val,
                         end_val)

    def __str__(self):
        return r'Π_{i=' + str(self.start_val) + r'}^' + f'str(self.end_val)({self.function}(i))'

    def get_explicit_definition(self):
        """ This function will try to get the explicit form of the sum using """

    @classmethod
    def get_example_input(cls) -> Tuple[Union[Set, Function], ...]:
        """
        function: f: N->R
        a: nat
        b: nat
        """
        function = Function(binding_quantity=(unpack(NaturalNumbers().generate), unpack(Reals().generate)))
        a, b = Set(binding_quantity=(unpack(NaturalNumbers().generate),)), Set(
            binding_quantity=(unpack(NaturalNumbers().generate),))
        return function, a, b
