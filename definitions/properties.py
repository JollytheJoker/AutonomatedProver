from abc import ABC, abstractmethod
from functools import cached_property
from typing import Tuple

from ExpressionTree import Node
from MObject import Object, Function
from Statement import Statement


class Property(ABC):
    @abstractmethod
    def __init__(self, *args):
        pass

    @abstractmethod
    def definition(self) -> Statement:
        """ Should define the defintion of this property """
        pass

    @abstractmethod
    def __str__(self):
        pass

    def __repr__(self):
        return f"{str(self)} : {self.definition()}"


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
    def generate(self) -> Tuple[Object, Statement]:
        """ Returns the definition for a given arguments """
        pass

    @abstractmethod
    def __str__(self):
        pass


class OperationDefinitionGenerator(DefinitionGenerator):
    """ Is used when defining a generall function, like the compliment of a set or the union of two sets """
    @abstractmethod
    @cached_property
    def operation(self) -> Function:
        pass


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

def unpack(obj):
    if isinstance(obj, Statement):
        if obj.is_leave_node:
            return unpack(obj)
    if isinstance(obj, Node):
        if not obj.argument_slots:
            return unpack(obj)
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

