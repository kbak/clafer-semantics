import Base
import ./Context.bend as Context
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/signature/Vocabulary.bend as Bounds

# SoSyM sections 5.3-5.5, 6.2.2 Figure 22 and Appendix 3 Figure 27.
# The Range payload is the existing multiplicity syntax, including invalid
# intervals; validity and default consistency are separate predicates.
type DeclKind is Data:
  Basic{}
  ReferenceSet{}
  ReferenceBag{}

type Reference is Data:
  BasicReference{}
  SetReference{+target: Context.DeclId}
  BagReference{+target: Context.DeclId}

def kind(reference: Reference) -> DeclKind:
  match reference:
    case BasicReference{}: Basic{}
    case SetReference{target}: ReferenceSet{}
    case BagReference{target}: ReferenceBag{}

def target(reference: Reference) -> Maybe<&2,Context.DeclId>:
  match reference:
    case BasicReference{}: None{}
    case SetReference{id}: Some{id}
    case BagReference{id}: Some{id}

type GroupCard is Data:
  Numeric{+range: Bounds.Range}
  Xor{}
  Or{}
  Mux{}
  Opt{}

type Multiplicity is Data:
  Multiplicity{+authored: Maybe<&2,Bounds.Range>,+effective: Bounds.Range}

type GroupMultiplicity is Data:
  GroupMultiplicity{+authored: Maybe<&2,GroupCard>,+effective: GroupCard}

type PrimitiveDomain is Data:
  IntDomain{}
  StringDomain{}
  BoolDomain{}

def primitive_name(domain: PrimitiveDomain) -> Name.Name:
  match domain:
    case IntDomain{}: Name.Name{"int",{==}}
    case StringDomain{}: Name.Name{"string",{==}}
    case BoolDomain{}: Name.Name{"bool",{==}}

type Origin is Data:
  SyntheticRoot{}
  Primitive{+domain: PrimitiveDomain}
  User{}

# [impl->req~clafer-resolved-syntax~1]
type Declaration is Data:
  Declaration{+id: Context.DeclId,+name: Name.Name,+origin: Origin,+reference: Reference,
    +super: Maybe<&2,Context.DeclId>,+authored_abstract: Bool,+abstract: Bool,
    +multiplicity: Multiplicity,+group: GroupMultiplicity,+constraints: List<&2,Context.Constraint>}

def id(d: Declaration) -> Context.DeclId:
  match d:
    case Declaration{id,name,origin,reference,super,authored_abstract,abstract,multiplicity,group,constraints}: id

def name(d: Declaration) -> Name.Name:
  match d:
    case Declaration{id,name,origin,reference,super,authored_abstract,abstract,multiplicity,group,constraints}: name

def origin(d: Declaration) -> Origin:
  match d:
    case Declaration{id,name,origin,reference,super,authored_abstract,abstract,multiplicity,group,constraints}: origin

def reference(d: Declaration) -> Reference:
  match d:
    case Declaration{id,name,origin,reference,super,authored_abstract,abstract,multiplicity,group,constraints}: reference

def super(d: Declaration) -> Maybe<&2,Context.DeclId>:
  match d:
    case Declaration{id,name,origin,reference,super,authored_abstract,abstract,multiplicity,group,constraints}: super

def authored_abstract(d: Declaration) -> Bool:
  match d:
    case Declaration{id,name,origin,reference,super,authored_abstract,abstract,multiplicity,group,constraints}: authored_abstract

def abstract(d: Declaration) -> Bool:
  match d:
    case Declaration{id,name,origin,reference,super,authored_abstract,abstract,multiplicity,group,constraints}: abstract

def multiplicity(d: Declaration) -> Multiplicity:
  match d:
    case Declaration{id,name,origin,reference,super,authored_abstract,abstract,multiplicity,group,constraints}: multiplicity

def group(d: Declaration) -> GroupMultiplicity:
  match d:
    case Declaration{id,name,origin,reference,super,authored_abstract,abstract,multiplicity,group,constraints}: group

def constraints(d: Declaration) -> List<&2,Context.Constraint>:
  match d:
    case Declaration{id,name,origin,reference,super,authored_abstract,abstract,multiplicity,group,constraints}: constraints

def authored_multiplicity(m: Multiplicity) -> Maybe<&2,Bounds.Range>:
  match m:
    case Multiplicity{authored,effective}: authored

def effective_multiplicity(m: Multiplicity) -> Bounds.Range:
  match m:
    case Multiplicity{authored,effective}: effective

def authored_group(g: GroupMultiplicity) -> Maybe<&2,GroupCard>:
  match g:
    case GroupMultiplicity{authored,effective}: authored

def effective_group(g: GroupMultiplicity) -> GroupCard:
  match g:
    case GroupMultiplicity{authored,effective}: effective
