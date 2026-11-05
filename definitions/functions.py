from typing import List, Tuple, Union
from Statement import Statement, LogicalOperation, MetaObject, Bool, create_shadow_version, generate_ac_invariants, \
    OPERATION_PROPERTIES, OperationProperties, Relation
from MObject import Set, Quantor, Function
from ExpressionTree import Node
from definitions.properties import *


class Graph(Property):
    def __init__(self, name: str, graph_set, function):
        super().__init__(name, graph_set, function)
        self.graph_set = graph_set
        if not isinstance(self.graph_set, Set):
            raise Exception("Given object is not of typ set")

        self.function = function
        if not instance_of_type(self.function, Function):
            raise Exception("Given object is not of type function")

    def definition(self) -> Statement:
        pass

    @staticmethod
    def generate(function: Union[Function, Node, Statement]):
        """ {(x, f(x)) | x in f.domain} """
        if not instance_of_type(function, Function):
            raise Exception(f"Can't generate the graph for {function}, since is not a function")



