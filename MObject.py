from __future__ import annotations

import uuid
from abc import abstractmethod, ABC
from dataclasses import dataclass, field
from enum import Enum
from functools import cached_property
from typing import Tuple, Union, Dict


class Quantor(Enum):
    FORALL = r'\forall'
    EXISTS = r'\exists'
    DEFINE = r'D'

    def unified_equal(self, other: 'Quantor') -> bool:
        """ Unifies exsits and define quantor into one 'type' and compares that """
        if self == Quantor.FORALL: return other == Quantor.FORALL
        return other == Quantor.DEFINE or other == Quantor.EXISTS

_ID_COUNTER: Dict[Tuple[Tuple[Object, ...], Quantor], int] = {}
def _generate_id(binding: Tuple[Object, ...], quantor: Quantor) -> int:
    key = (binding, quantor)
    if key not in _ID_COUNTER:
        _ID_COUNTER[key] = 1
    else:
        _ID_COUNTER[key] += 1
    return _ID_COUNTER[key]


@dataclass(frozen=True)
class Object(ABC):
    # TODO: Implement sort of meta objects: How to define Union function otherwise
    """Represents a mathematical object in the discourse space.

    Attributes:
        binding_quantity: Set of bound sets/spaces (B).
        quantor: Logical quantifier state (Q).
        obj_id: Unique identifier (id).
        association: Easy to read name.
    """
    binding_quantity: Tuple[Set, ...] = field(default_factory=tuple)
    quantor: Quantor = Quantor.DEFINE
    association: str = field(default_factory=lambda: str(uuid.uuid4())[:8])

    @cached_property
    def obj_id(self) -> Union[int, None]:
        return _generate_id(self.binding_quantity, self.quantor)

    @property
    @abstractmethod
    def as_tuple(self) -> Tuple:
        """ Tuple of the objects abstract representation """
        pass

    def __eq__(self, other: Object) -> bool:
        if type(self) is not type(other):
            return False
        # Only check for id's if any object was defined TODO: Is that really correct?
        if self.quantor == Quantor.DEFINE or other.quantor == Quantor.DEFINE:
            return self.binding_quantity == other.binding_quantity and self.quantor == other.quantor and self.obj_id == other.obj_id
        return self.binding_quantity == other.binding_quantity and self.quantor == other.quantor


@dataclass(frozen=True, eq=False)
class Set(Object):
    """ Mathematical set """
    nested_depth: int = field(default=1)

    def __post_init__(self):
        if self.nested_depth != 1 and not self.binding_quantity:
            raise Exception("Must give binding quantity (as bound) for variable or powerset definition")

    @property
    def as_tuple(self) -> Tuple:
        """ Tuple of the objects abstract representation (type, binding_quantity, nested_depth, quantor, id) """
        return type(self), self.binding_quantity, self.nested_depth, self.quantor, self.obj_id

    @property
    def powerSet(self) -> Set:
        """ Returns a powerSet of this object """
        return Set(binding_quantity=self.binding_quantity, quantor=self.quantor, association=f'P({self.association})', nested_depth=self.nested_depth + 1)

    def subset_of(self, other: Set) -> bool:
        """ Either self is other or self.binding_quantity is a subset of other else False """
        if self == other:
            return True
        if not self.binding_quantity:
            return False
        if len(self.binding_quantity) != len(other.binding_quantity):
            return False
        return all(set_self.subset_of(set_other) for set_self, set_other in zip(self.binding_quantity, other.binding_quantity))

    @property
    def super_set(self) -> Set:
        """ Reccursively searches to it's superset """
        if len(self.binding_quantity) == 0:
            return self
        if len(self.binding_quantity) == 1:
            return self.binding_quantity[0].super_set
        partial_super_sets = []
        for s in self.binding_quantity:
            partial_super_sets.append(s.super_set)
        return Set(binding_quantity=tuple(partial_super_sets))


    def __repr__(self):
        return f'(M, {self.binding_quantity}, {self.nested_depth}, {self.quantor}, {self.obj_id})'

    def __str__(self):
        if self.association:
            return f'{self.association}'
        if self.nested_depth > 0:
            if self.binding_quantity:
                return f'{self.quantor} Set_{self.obj_id} ⊆ {"" if self.nested_depth == 1 else f"P^{self.nested_depth - 1}("}{str(self.binding_quantity[0]) if len(self.binding_quantity) == 1 else "x".join(str(b) for b in self.binding_quantity)}{"" if self.nested_depth == 1 else ")"}'
            return f'{self.quantor} ElementrySet_{self.obj_id}'
        return f'{self.quantor} Variable_{self.obj_id} ∈ {"x".join(str(binding) for binding in self.binding_quantity)}'


@dataclass(frozen=True, eq=False)
class Function(Object):
    """ A base function that has exactly two values in its binding quantity an in- and output set """
    def __post_init__(self):
        if len(self.binding_quantity) != 2:
            raise Exception("Must give exactly two binding quantities, one input and one output")

    @property
    def as_tuple(self) -> Tuple:
        """ Tuple of the objects abstract representation (type, binding_quantity, quantor, id). """
        return type(self), self.binding_quantity, self.quantor, self.obj_id

    @cached_property
    def domain(self) -> Set:
        return self.binding_quantity[0]

    @cached_property
    def codomain(self) -> Set:
        return self.binding_quantity[1]

    def __repr__(self):
        return f'(F, {self.binding_quantity}, {self.quantor}, {self.obj_id})'

    def __str__(self):
        if self.association:
            return f'{self.association}'
        return f'{self.quantor} Function_{self.obj_id}: {str(self.binding_quantity[0])} -> {str(self.binding_quantity[1])}'
