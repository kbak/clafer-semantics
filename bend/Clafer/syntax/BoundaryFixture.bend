import Base
import ./Context.bend as Context
import ./Data.bend as Syntax
import ./SourceFixture.bend as Source
import ./Fixture.bend as Fixture
import ./Resolution.bend as Resolution
import ./Traversal.bend as Traversal
import ./Kinds.bend as Kinds

# Resolution uses actual containment entries, preserving repeated scope/domain
# occurrences independently of binder identity uniqueness.
# [proof->req~clafer-constraint-boundary~1]
def known_first() -> Traversal.Known(Fixture.ast(),Context.DeclId{1n}):
  (Traversal.Located{Source.first(),Some{Context.DeclId{0n}},1n},(Inr{Inl{{==}}},{==}))

def known_second() -> Traversal.Known(Fixture.ast(),Context.DeclId{2n}):
  (Traversal.Located{Source.second(),Some{Context.DeclId{0n}},1n},(Inr{Inr{Inr{Inl{{==}}}}},{==}))

def resolved() -> Resolution.Resolved(id => Traversal.Known(Fixture.ast(),id),Source.constraint()):
  (known_first(),((known_first(),(known_second(),(known_first(),Unit{}))),((absent => absent,Unit{}),((known_second(),(known_first(),(known_second(),Unit{}))),Unit{}))))

# [proof->req~clafer-input-wellformedness~1]
def specialization() -> Kinds.CanExtend(Syntax.kind(Syntax.reference(Source.first())),Syntax.kind(Syntax.reference(Source.second()))):
  Kinds.sound(Syntax.ReferenceSet{},Syntax.ReferenceBag{},{==})
