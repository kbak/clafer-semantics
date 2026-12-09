import Base
import ./SourceFixture.bend as Source
import ./ProofHelpers.bend as Helper
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Traversal.bend as Traversal
import ../../FormalCD/structure/Name.bend as Name

# The mutation preserves the actual containment shape for every substituted ID.
# [proof->req~clafer-finite-traversal~1]
def occurrence_count(+id: Nat) -> {List.length(&2,Traversal.Located,Traversal.ast_entries(Source.sample(id))) == 9n : Nat}:
  {==}

# [proof->req~clafer-resolved-syntax~1]
def repeated_names() -> Name.Same(Syntax.name(Source.basic(2n)),Syntax.name(Source.set())):
  {==}

def distinct_ids(same: {Syntax.id(Source.basic(2n)) == Syntax.id(Source.set()) : Context.DeclId}) -> Empty:
  Helper.not_id(2n,3n,{==},same)

# [proof->req~clafer-finite-traversal~1]
def reference_cycle() -> {Syntax.target(Syntax.reference(Source.set())) == Some{Syntax.id(Source.bag())} : Maybe<&2,Context.DeclId>} & {Syntax.target(Syntax.reference(Source.bag())) == Some{Syntax.id(Source.set())} : Maybe<&2,Context.DeclId>}:
  ({==},{==})
