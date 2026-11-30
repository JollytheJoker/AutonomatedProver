from abc import abstractmethod
from functools import cached_property
from typing import Tuple, overload, Union
from Statement import Statement, LogicalOperation, Relation, Property
from MObject import Set, Quantor, Function, Object
from ExpressionTree import Node
from definitions.NumberSystems import Reals, Zero, Add
from definitions.properties import instance_check_and_exception_raise, to_statement, \
    DefinitionGenerator, unpack, get_codomain, OperationDefinitionGenerator, get_domain, build_and_combined_statement, \
    NODE_DEFINITIONS
from definitions.setTheory import EmptySet, SetFamilyUnion, SetIntersection, SetCompliment, Subsetq, SetDifference, \
    SetEqual, PreimageSet


