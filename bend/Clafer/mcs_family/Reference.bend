import Base
import ../syntax/Data.bend as Syntax
import ../shape/Roles.bend as Roles

# SoSyM Table 7: references contain already resolved arbitrary owners.
# [impl->req~clafer-mcs-disciplines~1]
type Reference<-C: Data> is Data:
  Basic{}
  Set{+target: C}
  Bag{+target: C}

def kind(-C: Data,reference: Reference<C>) -> Syntax.DeclKind:
  match reference:
    case Basic{}: Syntax.Basic{}
    case Set{target}: Syntax.ReferenceSet{}
    case Bag{target}: Syntax.ReferenceBag{}

def target(-C: Data,reference: Reference<C>) -> Maybe<&2,C>:
  match reference:
    case Basic{}: None{}
    case Set{target}: Some{target}
    case Bag{target}: Some{target}

def present(-C: Data,value: Maybe<&2,C>) -> Bool:
  match value:
    case None{}: False{}
    case Some{target}: True{}

def get(-C: Data,value: Maybe<&2,C>,fallback: C) -> C:
  match value:
    case None{}: fallback
    case Some{target}: target

# [proof->req~clafer-mcs-disciplines~1]
def target_iff(-C: Data,+reference: Reference<C>) -> {present(C,target(C,reference)) == Roles.reference(kind(C,reference)) : Bool}:
  match reference:
    case Basic{}: {==}
    case Set{target}: {==}
    case Bag{target}: {==}
