from abc import ABC, abstractmethod
from functools import cached_property
from typing import Tuple, Union, Dict

from ExpressionTree import Node
from MObject import Object, Function, Quantor, Set
from Statement import Statement, LogicalOperation, Property, Relation


class DefinitionGenerator(ABC):
    @abstractmethod
    def __init__(self, *args):
        pass

    @classmethod
    def fullfills_requierments(cls, *args) -> bool:
        """ Checks if an objects fullfills requierments to be a valid instance """
        try:
            cls(*args)
            return True
        except Exception(BaseException):
            return False

    @abstractmethod
    @cached_property
    def generate(self) -> Node:
        """ Returns the definition for a given arguments """
        pass

    @cached_property
    def generator_definition(self):
        try:
            return NODE_DEFINITIONS[self.generate]
        except KeyError:
            obj = self.generate
            return NODE_DEFINITIONS[obj]

    @abstractmethod
    def __str__(self):
        pass

    @classmethod
    @abstractmethod
    def get_example_input(cls) -> Tuple[Object]:
        """ Returns example object that can be (most generally) used to create an instance of this class. """
        pass


class OperationDefinitionGenerator(DefinitionGenerator):
    """ Is used when defining a generall operation, like the compliment of a set or the union of two sets """
    @abstractmethod
    @cached_property
    def operation(self) -> Function:
        pass


class FunctionDefinitionGenerator(OperationDefinitionGenerator):
    """ Is used when defining a concrete function, such as the identity function """
    @abstractmethod
    def __call__(self, x) -> Statement:
        pass

    @cached_property
    def generate(self) -> Node:
        """ returns the operation and operation(x)=it's definition """
        x = Set(binding_quantity=(self.operation.domain, ), quantor=Quantor.FORALL)
        NODE_DEFINITIONS[Node(self.operation)] = Statement(Relation.EQUAL, Statement(Node(self.operation).insert_argument(x)), self(x))
        return Node(self.operation)


# Helper for comparisions
def instance_of_type(obj, t: type) -> bool:
    if isinstance(obj, Object):
        return isinstance(obj, t)
    if isinstance(obj, Node):
        return isinstance(obj.node_object, t)
    if isinstance(obj, Statement):
        return instance_of_type(obj.node_function, t)
    return False

def instance_check_and_exception_raise(obj, t: type):
    if not instance_of_type(obj, t):
        raise Exception(f"{obj} is not an instance of {t}")

def to_statement(obj):
    if isinstance(obj, Object):
        return to_statement(Node(obj))
    if isinstance(obj, Node):
        return Statement(obj)
    return obj

def unpack(obj) -> Union[Set, Function, Object]:
    def _unpack(_obj):
        if isinstance(_obj, Statement):
            if _obj.is_leave_node:
                return _unpack(obj.node_function)
        if isinstance(_obj, Node):
            if not _obj.argument_slots:
                return _obj.math_object
            return _obj.node_object
        return _obj
    return _unpack(obj)

def reduce(obj):
    if isinstance(obj, Statement):
        if obj.is_leave_node:
            return reduce(obj.node_function)
    if isinstance(obj, Node):
        if not obj.argument_slots:
            return obj.math_object
    return obj

def get_domain(function):
    """ Unpacks the statement to get the function and returns domain """
    if isinstance(function, Statement):
        return get_domain(function.node_function)
    if isinstance(function, Node):
        return get_domain(function.node_object)
    if isinstance(function, Function):
        return function.domain
    raise Exception(f"Can't get domain of {function}")

def get_codomain(function):
    """ Unpacks the statement to get the function and returns codomain """
    if isinstance(function, Statement):
        return get_codomain(function.node_function)
    if isinstance(function, Node):
        return get_codomain(function.node_object)
    if isinstance(function, Function):
        return function.codomain
    raise Exception(f"Can't get codomain of {function}")

def build_and_combined_statement(*conditions: Union[Statement, Property]):
    if len(conditions) < 2:
        raise Exception(f"Can't create with less than two conditions")
    res = conditions[0] if isinstance(conditions[0], Statement) else Statement(conditions[0])
    for c in conditions[1:]:
        if isinstance(c, Property):
            c = Statement(c)
        res = Statement(LogicalOperation.AND, res, c)
    return res


# When generating an object, it must also put its definition into this set
NODE_DEFINITIONS: Dict[Node, Statement] = {}

