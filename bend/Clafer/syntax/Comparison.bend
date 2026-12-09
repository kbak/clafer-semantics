import Base
import ./Context.bend as Context
import ./Data.bend as Syntax
import ./SourceFixture.bend as Source
import ./Fixture.bend as Fixture
import ./Forest.bend as Forest
import ./Traversal.bend as Traversal
import ./Defaults.bend as Defaults
import ./CandidateTraversal.bend as CandidateTraversal
import ./CandidateDefault.bend as CandidateDefault
import ../../DPGraph/signature/Vocabulary.bend as Bounds

def decimal(values: List<&2,Nat>,acc: Nat) -> Nat:
  match values:
    case []: acc
    case digit <> rest: decimal(rest,Nat.add(Nat.mul(10n,acc),digit))

def parent_id(parent: Maybe<&2,Context.DeclId>) -> Nat:
  match parent:
    case None{}: 0n
    case Some{id}: Context.decl_value(id)

def lower(range: Bounds.Range) -> Nat:
  match range:
    case Bounds.Range{lower,upper}: lower

def opt(group: Syntax.GroupCard) -> Nat:
  match group:
    case Syntax.Numeric{range}: 0n
    case Syntax.Xor{}: 0n
    case Syntax.Or{}: 0n
    case Syntax.Mux{}: 0n
    case Syntax.Opt{}: 1n

def bit(value: Bool) -> Nat:
  match value:
    case False{}: 0n
    case True{}: 1n

# Every observation is read from actual source fields, total ordinal lookups,
# production default operations, or the result of the certified structural fold.
# [impl->req~clafer-resolved-syntax~1]
def main() -> List<&2,Nat>:
  [List.length(&2,Traversal.Located,Fixture.entries()),
   Context.decl_value(Syntax.id(Traversal.declaration(Fixture.third()))),
   Context.decl_value(Syntax.id(Traversal.declaration(Fixture.fourth()))),
   parent_id(Traversal.parent(Fixture.third())),Traversal.depth(Fixture.third()),
   decimal(Fixture.postorder(),0n),
   List.length(&2,Context.Constraint,Syntax.constraints(Source.first())),
   List.length(&2,Context.DeclId,Context.constraint_scope(Source.constraint())),
   Context.decl_value(Fixture.scope_first()),Context.decl_value(Fixture.scope_last()),
   List.length(&2,Context.DeclId,Context.binder_domain(Source.binder())),
   Context.decl_value(Fixture.domain_first()),Context.decl_value(Fixture.domain_last()),
   lower(Defaults.child_default(Syntax.Opt{})),lower(Defaults.child_default(Syntax.Numeric{Source.unrestricted()})),
   lower(Syntax.effective_multiplicity(Syntax.multiplicity(Defaults.apply(Source.leaf(),Some{Source.first()},None{})))),
   opt(Syntax.effective_group(Syntax.group(Defaults.apply(Source.first(),Some{Source.root()},Some{Source.second()})))),
   bit(Syntax.abstract(Defaults.apply(Source.abstract_child(),Some{Source.abstract_parent()},None{}))),
   List.length(&2,Traversal.Located,CandidateTraversal.entries(Source.root(),Fixture.children(),Forest.EmptyForest{},None{},0n)),
   lower(CandidateDefault.child_default(Defaults.inherited_group(Some{Source.second()})))]
