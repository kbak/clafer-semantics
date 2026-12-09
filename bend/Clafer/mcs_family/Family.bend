import Base
import ./Reference.bend as Reference
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../shape/Recipe.bend as Recipe
import ../shape/Slots.bend as Slots
import ../shape/Roles.bend as Roles
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/signature/Vocabulary.bend as Bounds
import ../../DPGraph/semantic/Function.bend as Fn

# Exact resolved Family fields. Effective values are not defaulted again.
# Group metadata remains intact and introduces no extra validity clause.
# [impl->req~clafer-compile-group-data~1]
# [impl->req~clafer-mcs-disciplines~1]
type Row<-C: Data> is Data:
  Row{+parent: Maybe<&2,C>,+reference: Reference.Reference<C>,+super: Maybe<&2,C>,
      +origin: Syntax.Origin,+abstract: Bool,+name: Name.Name,+multiplicity: Bounds.Range,+group: Syntax.GroupMultiplicity}

def parent(-C: Data,row: Row<C>) -> Maybe<&2,C>:
  match row:
    case Row{p,r,s,o,a,n,m,g}: p

def reference(-C: Data,row: Row<C>) -> Reference.Reference<C>:
  match row:
    case Row{p,r,s,o,a,n,m,g}: r

def super(-C: Data,row: Row<C>) -> Maybe<&2,C>:
  match row:
    case Row{p,r,s,o,a,n,m,g}: s

def origin(-C: Data,row: Row<C>) -> Syntax.Origin:
  match row:
    case Row{p,r,s,o,a,n,m,g}: o

def abstract(-C: Data,row: Row<C>) -> Bool:
  match row:
    case Row{p,r,s,o,a,n,m,g}: a

def name(-C: Data,row: Row<C>) -> Name.Name:
  match row:
    case Row{p,r,s,o,a,n,m,g}: n

def multiplicity(-C: Data,row: Row<C>) -> Bounds.Range:
  match row:
    case Row{p,r,s,o,a,n,m,g}: m

def group(-C: Data,row: Row<C>) -> Syntax.GroupMultiplicity:
  match row:
    case Row{p,r,s,o,a,n,m,g}: g

def shape(-C: Data,+row: Row<C>) -> Recipe.Code:
  Recipe.Code{Reference.kind(C,reference(C,row)),Reference.present(C,parent(C,row)),name(C,row),multiplicity(C,row)}

type Code<-C: Data> is Data:
  Code{+root: C,+rows: Fn.Code<C,Row<C>>}

def root(-C: Data,code: Code<C>) -> C:
  match code:
    case Code{root,rows}: root

def rows(-C: Data,code: Code<C>) -> Fn.Code<C,Row<C>>:
  match code:
    case Code{root,rows}: rows

# Wrappers retain the erased family index without evaluating its description
# as a live type. Their sole fields are the original role slots.
type ClassBox<-C: Data,-lookup: C -> Row<C>,-c: C> is Data:
  ClassBox{+slot: Recipe.Classes(shape(C,lookup(c)))}

type MapBox<-C: Data,-lookup: C -> Row<C>,-c: C> is Data:
  MapBox{+slot: Recipe.Maps(shape(C,lookup(c)))}

# Type-level role carriers may inspect the fixed description; live observation
# is supplied separately when an executable action needs an actual row.
def Classes(-C: Data,code: Code<C>,c: C) -> Data:
  match code:
    case Code{root,Fn.Code{row}}: ClassBox<C,row,c>

def Maps(-C: Data,code: Code<C>,c: C) -> Data:
  match code:
    case Code{root,Fn.Code{row}}: MapBox<C,row,c>

def shapes(-C: Data,code: Code<C>) -> Fn.Code<C,Recipe.Code>:
  Fn.compose(C,Row<C>,Recipe.Code,rows(C,code),Fn.Code{x => shape(C,x)})

def parents(-C: Data,code: Code<C>) -> Fn.Code<C,Maybe<&2,C>>:
  Fn.compose(C,Row<C>,Maybe<&2,C>,rows(C,code),Fn.Code{parent(C)})

def supers(-C: Data,code: Code<C>) -> Fn.Code<C,Maybe<&2,C>>:
  Fn.compose(C,Row<C>,Maybe<&2,C>,rows(C,code),Fn.Code{super(C)})

def Live(-C: Data,+code: Code<C>) -> Type:
  Fn.Realizes(C,Row<C>,rows(C,code))

def ParentAt(-C: Data,code: Code<C>,-c: C,-value: Maybe<&2,C>) -> Data:
  match code:
    case Code{root,Fn.Code{row}}: {parent(C,row(c)) == value : Maybe<&2,C>}

def ReferenceAt(-C: Data,code: Code<C>,-c: C,-value: Reference.Reference<C>) -> Data:
  match code:
    case Code{root,Fn.Code{row}}: {reference(C,row(c)) == value : Reference.Reference<C>}

def SuperAt(-C: Data,code: Code<C>,-c: C,-value: Maybe<&2,C>) -> Data:
  match code:
    case Code{root,Fn.Code{row}}: {super(C,row(c)) == value : Maybe<&2,C>}

def OriginAt(-C: Data,code: Code<C>,-c: C,-value: Syntax.Origin) -> Data:
  match code:
    case Code{root,Fn.Code{row}}: {origin(C,row(c)) == value : Syntax.Origin}

def AbstractAt(-C: Data,code: Code<C>,-c: C,-value: Bool) -> Data:
  match code:
    case Code{root,Fn.Code{row}}: {abstract(C,row(c)) == value : Bool}

type ValidBounds<-range: Bounds.Range> is Data:
  ValidBounds{+proof: Defaults.ValidRange(range)}

def BoundsAt(-C: Data,code: Code<C>,-c: C) -> Data:
  match code:
    case Code{root,Fn.Code{row}}: ValidBounds<multiplicity(C,row(c))>

def ParentSame(-C: Data,code: Code<C>,-c: C,-p: C) -> Data:
  match code:
    case Code{root,Fn.Code{row}}: {parent(C,row(c)) == parent(C,row(p)) : Maybe<&2,C>}

def parent_observation(-C: Data,+code: Code<C>,+c: C,+value: Maybe<&2,C>,same: ParentAt(C,code,c,value)) -> Fn.At(C,Maybe<&2,C>,parents(C,code),c,value):
  match code:
    case Code{root,Fn.Code{row}}: Equal.sym(Maybe<&2,C>,parent(C,row(c)),value,same)

def super_observation(-C: Data,+code: Code<C>,+c: C,+value: Maybe<&2,C>,same: SuperAt(C,code,c,value)) -> Fn.At(C,Maybe<&2,C>,supers(C,code),c,value):
  match code:
    case Code{root,Fn.Code{row}}: Equal.sym(Maybe<&2,C>,super(C,row(c)),value,same)

def TargetAt(-C: Data,code: Code<C>,-c: C,-value: Maybe<&2,C>) -> Data:
  match code:
    case Code{root,Fn.Code{row}}: {Reference.target(C,reference(C,row(c))) == value : Maybe<&2,C>}

# [impl->req~clafer-compile-group-data~1]
def groups(-C: Data,code: Code<C>) -> Fn.Code<C,Syntax.GroupMultiplicity>:
  Fn.compose(C,Row<C>,Syntax.GroupMultiplicity,rows(C,code),Fn.Code{group(C)})

# The actual authored/effective group value survives observation unchanged.
# [proof->req~clafer-compile-group-data~1]
def group_observation(-C: Data,+code: Code<C>,+c: C,+actual: Row<C>,same: Fn.At(C,Row<C>,rows(C,code),c,actual)) ->
    Fn.At(C,Syntax.GroupMultiplicity,groups(C,code),c,group(C,actual)):
  match code:
    case Code{root,Fn.Code{lookup}}: Equal.cong(Row<C>,Syntax.GroupMultiplicity,group(C),actual,lookup(c),same)
