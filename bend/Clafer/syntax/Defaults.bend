import Base
import ./Data.bend as Syntax
import ./Context.bend as Context
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/signature/Vocabulary.bend as Bounds
import ../../DPGraph/navigation/FiniteOrder.bend as Natural

# Range syntax is shared with DPGraph multiplicities. Bounds remain inspectable.
def one() -> Bounds.Range:
  Bounds.Range{1n,Bounds.Finite{1n}}

def optional() -> Bounds.Range:
  Bounds.Range{0n,Bounds.Finite{1n}}

def unrestricted() -> Bounds.Range:
  Bounds.Range{0n,Bounds.Unbounded{}}

def ValidRange(range: Bounds.Range) -> Data:
  match range:
    case Bounds.Range{lower,upper}:
      match upper:
        case Bounds.Finite{n}: Natural.LE(lower,n)
        case Bounds.Unbounded{}: Unit

def group_range(group: Syntax.GroupCard) -> Bounds.Range:
  match group:
    case Syntax.Numeric{r}: r
    case Syntax.Xor{}: one()
    case Syntax.Or{}: Bounds.Range{1n,Bounds.Unbounded{}}
    case Syntax.Mux{}: optional()
    case Syntax.Opt{}: unrestricted()

# Accepted evolution of Appendix 3: opt retains its keyword provenance; only
# the numeric 0..* group supplies the 1..1 child default.
# [impl->req~clafer-resolved-syntax~1]
def child_default(group: Syntax.GroupCard) -> Bounds.Range:
  match group:
    case Syntax.Numeric{Bounds.Range{lower,upper}}:
      match lower:
        case 0n:
          match upper:
            case Bounds.Finite{n}: optional()
            case Bounds.Unbounded{}: one()
        case 1n+p: optional()
    case Syntax.Xor{}: optional()
    case Syntax.Or{}: optional()
    case Syntax.Mux{}: optional()
    case Syntax.Opt{}: optional()

def select(-A: Data,value: Maybe<&2,A>,fallback: A) -> A:
  match value:
    case None{}: fallback
    case Some{x}: x

def inherited_group(super: Maybe<&2,Syntax.Declaration>) -> Syntax.GroupCard:
  match super:
    case None{}: Syntax.Numeric{unrestricted()}
    case Some{d}: Syntax.effective_group(Syntax.group(d))

def parent_bounds(parent: Maybe<&2,Syntax.Declaration>) -> Bounds.Range:
  match parent:
    case None{}: one()
    case Some{d}: child_default(Syntax.effective_group(Syntax.group(d)))

def parent_abstract(parent: Maybe<&2,Syntax.Declaration>) -> Bool:
  match parent:
    case None{}: False{}
    case Some{d}: Syntax.abstract(d)

# Independent consistency rule for supplied effective metadata. It never
# validates unrelated AST conditions or silently rewrites the input.
# [impl->req~clafer-input-wellformedness~1]
def Defaults(+d: Syntax.Declaration,+parent: Maybe<&2,Syntax.Declaration>,super: Maybe<&2,Syntax.Declaration>) -> Type:
  {Syntax.effective_group(Syntax.group(d)) == select(Syntax.GroupCard,Syntax.authored_group(Syntax.group(d)),inherited_group(super)) : Syntax.GroupCard} &
  ({Syntax.effective_multiplicity(Syntax.multiplicity(d)) == select(Bounds.Range,Syntax.authored_multiplicity(Syntax.multiplicity(d)),parent_bounds(parent)) : Bounds.Range} &
   {Syntax.abstract(d) == Bool.or(Syntax.authored_abstract(d),parent_abstract(parent)) : Bool})

# A local operation filling only effective values, with exact consistency proof.
def apply(+d: Syntax.Declaration,+parent: Maybe<&2,Syntax.Declaration>,super: Maybe<&2,Syntax.Declaration>) -> Syntax.Declaration:
  match d:
    case Syntax.Declaration{id,name,origin,reference,sup,authored_abstract,abstract,Syntax.Multiplicity{ma,me},Syntax.GroupMultiplicity{ga,ge},constraints}:
      Syntax.Declaration{id,name,origin,reference,sup,authored_abstract,Bool.or(authored_abstract,parent_abstract(parent)),
        Syntax.Multiplicity{ma,select(Bounds.Range,ma,parent_bounds(parent))},
        Syntax.GroupMultiplicity{ga,select(Syntax.GroupCard,ga,inherited_group(super))},constraints}

# [proof->req~clafer-input-wellformedness~1]
def apply_correct(+d: Syntax.Declaration,+parent: Maybe<&2,Syntax.Declaration>,+super: Maybe<&2,Syntax.Declaration>) -> Defaults(apply(d,parent,super),parent,super):
  match d:
    case Syntax.Declaration{id,name,origin,reference,sup,aa,abs,Syntax.Multiplicity{ma,me},Syntax.GroupMultiplicity{ga,ge},cs}:
      ({==},({==},{==}))

# [proof->req~clafer-resolved-syntax~1]
def numeric_unrestricted_child() -> {child_default(Syntax.Numeric{unrestricted()}) == one() : Bounds.Range}:
  {==}

# [proof->req~clafer-resolved-syntax~1]
def opt_child() -> {child_default(Syntax.Opt{}) == optional() : Bounds.Range}:
  {==}

# [proof->req~clafer-resolved-syntax~1]
def opt_range() -> {group_range(Syntax.Opt{}) == group_range(Syntax.Numeric{unrestricted()}) : Bounds.Range}:
  {==}

# [proof->req~clafer-resolved-syntax~1]
def numeric_finite_child(+lower: Nat,+upper: Nat) -> {child_default(Syntax.Numeric{Bounds.Range{lower,Bounds.Finite{upper}}}) == optional() : Bounds.Range}:
  match lower:
    case 0n: {==}
    case 1n+p: {==}

# [proof->req~clafer-resolved-syntax~1]
def numeric_positive_child(+lower: Nat,+upper: Bounds.Upper) -> {child_default(Syntax.Numeric{Bounds.Range{1n+lower,upper}}) == optional() : Bounds.Range}:
  {==}

# Filling effective values preserves every authored field and resolved edge.
# [proof->req~clafer-resolved-syntax~1]
def apply_preserves(+d: Syntax.Declaration,+parent: Maybe<&2,Syntax.Declaration>,+super: Maybe<&2,Syntax.Declaration>) ->
    {Syntax.id(apply(d,parent,super)) == Syntax.id(d) : Context.DeclId} &
    {Syntax.name(apply(d,parent,super)) == Syntax.name(d) : Name.Name} &
    {Syntax.origin(apply(d,parent,super)) == Syntax.origin(d) : Syntax.Origin} &
    {Syntax.reference(apply(d,parent,super)) == Syntax.reference(d) : Syntax.Reference} &
    {Syntax.super(apply(d,parent,super)) == Syntax.super(d) : Maybe<&2,Context.DeclId>} &
    {Syntax.authored_abstract(apply(d,parent,super)) == Syntax.authored_abstract(d) : Bool} &
    {Syntax.constraints(apply(d,parent,super)) == Syntax.constraints(d) : List<&2,Context.Constraint>} &
    {Syntax.authored_multiplicity(Syntax.multiplicity(apply(d,parent,super))) == Syntax.authored_multiplicity(Syntax.multiplicity(d)) : Maybe<&2,Bounds.Range>} &
    {Syntax.authored_group(Syntax.group(apply(d,parent,super))) == Syntax.authored_group(Syntax.group(d)) : Maybe<&2,Syntax.GroupCard>}:
  match d:
    case Syntax.Declaration{id,name,origin,reference,sup,aa,abs,Syntax.Multiplicity{ma,me},Syntax.GroupMultiplicity{ga,ge},cs}:
      ({==},{==},{==},{==},{==},{==},{==},{==},{==})

# [proof->req~clafer-resolved-syntax~1]
def authored_override(-A: Data,+value: A,+fallback: A) -> {select(A,Some{value},fallback) == value : A}:
  {==}

# The complete effective group is inherited, including its keyword constructor.
# [proof->req~clafer-resolved-syntax~1]
def group_inherited(+super: Syntax.Declaration) -> {select(Syntax.GroupCard,None{},inherited_group(Some{super})) == Syntax.effective_group(Syntax.group(super)) : Syntax.GroupCard}:
  {==}
