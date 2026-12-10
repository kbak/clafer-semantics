import Base
import ./SourceFixture.bend as Source
import ./Candidate.bend as Candidate
import ./Positive.bend as Positive
import ./Negative.bend as Negative
import ./WellFormed.bend as Input
import ./Occurrence.bend as Occurrence
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Traversal.bend as Traversal
import ../../DPGraph/signature/Index.bend as Index

def accept(proof: Input.WellFormed<Source.original()>) -> Nat:
  1n

def reject(-ast: Traversal.AST,proof: Input.WellFormed<ast> -> Empty) -> Nat:
  0n

def target(value: Maybe<&2,Context.DeclId>) -> Nat:
  match value:
    case None{}: 0n
    case Some{id}: Context.decl_value(id)

def bit(value: Bool) -> Nat:
  match value:
    case False{}: 0n
    case True{}: 1n

# Status values consume actual full-clause certificates and their refutations.
# Source observations read the complete AST, including the mutated declaration.
# [impl->req~clafer-input-wellformedness~1]
def main() -> List<&2,Nat>:
  [accept(Positive.sample_valid()),
   List.length(&2,Traversal.Located,Traversal.ast_entries(Candidate.ast())),
   bit(Bool.and(Nat.is_eq(target(Syntax.target(Syntax.reference(Source.set()))),4n),Nat.is_eq(target(Syntax.target(Syntax.reference(Source.bag()))),3n))),
   reject(Source.duplicate(),Negative.duplicate),reject(Source.orphan(),Negative.orphan),
   reject(Source.bad_parents(),Negative.bad_parents),reject(Source.bad_kind(),Negative.bad_kind),
   reject(Source.self_super(),Negative.self_super),reject(Source.cyclic_super(),Negative.cyclic_super),
   reject(Source.bad_primitive(),Negative.bad_primitive),reject(Source.bad_scope(),Negative.bad_scope),
   reject(Source.bad_domain(),Negative.bad_domain),
   Context.decl_value(Occurrence.id(Candidate.ast(),Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}))]
