import Base
import ../../FormalCD/structure/Name.bend as Name

# SoSyM section 6.2.2 Figure 22 and Appendix 4/D.2: resolved identities are
# unbounded natural values, distinct from Unicode display names and occurrences.
# [impl->req~clafer-resolved-syntax~1]
type DeclId is Data:
  DeclId{+value: Nat}

type BinderId is Data:
  BinderId{+value: Nat}

def decl_value(id: DeclId) -> Nat:
  match id:
    case DeclId{value}: value

def binder_value(id: BinderId) -> Nat:
  match id:
    case BinderId{value}: value

# Lists retain position and multiplicity, including repeated domain references.
# [impl->req~clafer-constraint-boundary~1]
type Binder is Data:
  Binder{+id: BinderId,+name: Name.Name,+domain: List<&2,DeclId>}

def binder_id(b: Binder) -> BinderId:
  match b:
    case Binder{id,name,domain}: id

def binder_name(b: Binder) -> Name.Name:
  match b:
    case Binder{id,name,domain}: name

def binder_domain(b: Binder) -> List<&2,DeclId>:
  match b:
    case Binder{id,name,domain}: domain

# The opaque body identity is separate from declaration and binder identities.
# Binder order is outermost first; no expression or resolver is imported here.
# [impl->req~clafer-constraint-boundary~1]
type Constraint is Data:
  Constraint{+id: Nat,+context: DeclId,+scope: List<&2,DeclId>,+binders: List<&2,Binder>}

def constraint_id(c: Constraint) -> Nat:
  match c:
    case Constraint{id,context,scope,binders}: id

def constraint_context(c: Constraint) -> DeclId:
  match c:
    case Constraint{id,context,scope,binders}: context

def constraint_scope(c: Constraint) -> List<&2,DeclId>:
  match c:
    case Constraint{id,context,scope,binders}: scope

def constraint_binders(c: Constraint) -> List<&2,Binder>:
  match c:
    case Constraint{id,context,scope,binders}: binders
