import Base
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Lists.bend as Lists
import ../syntax/Kinds.bend as Kinds
import ../syntax/Resolution.bend as Resolution
import ../syntax/Traversal.bend as Traversal
import ../syntax/Natural.bend as Natural
import ./SourceFixture.bend as Source
import ./Occurrence.bend as Occurrence
import ./Project.bend as Project
import ./WellFormed.bend as Input
import ./Consequences.bend as Consequences
import ./Facts.bend as Facts
import ./Rank.bend as Rank
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../FormalCD/structure/Name.bend as Name

# Rejections project the actual full input-validity record. No Boolean
# fixture classifier substitutes for the original semantic condition.
def option_number(value: Maybe<&2,Context.DeclId>) -> Nat:
  match value:
    case None{}: 100n
    case Some{id}: Context.decl_value(id)

# [proof->req~clafer-input-wellformedness~1]
def duplicate_unique(unique: Lists.Nodup(Context.DeclId,Occurrence.ids(Traversal.ast_entries(Source.duplicate())))) -> Empty:
  match unique:
    case (root,(first,rest)): first(Inl{{==}})

# [proof->req~clafer-input-wellformedness~1]
def orphan(valid: Input.WellFormed<Source.orphan()>) -> Empty:
  Logic.false_true(Project.parentless_abstract(Source.orphan(),valid,Index.NextIndex{Index.ZeroIndex{}},{==},
    same => Logic.false_true(Equal.cong(Context.DeclId,Bool,x => Nat.is_eq(Context.decl_value(x),0n),Context.DeclId{2n},Context.DeclId{0n},same))))

# [proof->req~clafer-input-wellformedness~1]
def bad_parents(valid: Input.WellFormed<Source.bad_parents()>) -> Empty:
  Logic.false_true(Equal.cong(Maybe<&2,Context.DeclId>,Bool,x => Nat.is_eq(option_number(x),0n),Some{Context.DeclId{9n}},Some{Context.DeclId{0n}},
    Project.inheritance_parent(Source.bad_parents(),valid,Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}},Index.NextIndex{Index.ZeroIndex{}},{==},
      absent => Logic.false_true(Equal.cong(Maybe<&2,Context.DeclId>,Bool,x => Nat.is_eq(option_number(x),100n),Some{Context.DeclId{0n}},None{},absent)))))

# [proof->req~clafer-input-wellformedness~1]
def bad_kind(valid: Input.WellFormed<Source.bad_kind()>) -> Empty:
  Logic.false_true(Kinds.complete(Syntax.Basic{},Syntax.ReferenceSet{},Project.inheritance_kind(Source.bad_kind(),valid,Index.NextIndex{Index.ZeroIndex{}},Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}},{==})))

# [proof->req~clafer-input-wellformedness~1]
def self_super(valid: Input.WellFormed<Source.self_super()>) -> Empty:
  Consequences.no_self_super(Source.self_super(),valid,Index.NextIndex{Index.ZeroIndex{}})({==})

# [proof->req~clafer-input-wellformedness~1]
def cyclic_super(valid: Input.WellFormed<Source.cyclic_super()>) -> Empty:
  +ranked: Facts.Ranked<Source.cyclic_super()> = Project.inheritance_rank(Source.cyclic_super(),valid)
  +table: List<&2,Rank.Entry> = Facts.ranks(Source.cyclic_super(),ranked)
  +m: Nat = Rank.value(table,Context.DeclId{2n})
  +n: Nat = Rank.value(table,Context.DeclId{3n})
  Rank.strict_irrefl(m,Natural.trans(1n+m,1n+n,m,
    Natural.step(1n+m,n,Facts.super_lower(Source.cyclic_super(),table,Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}},Index.NextIndex{Index.ZeroIndex{}},Facts.ranking(Source.cyclic_super(),ranked),{==})),
    Facts.super_lower(Source.cyclic_super(),table,Index.NextIndex{Index.ZeroIndex{}},Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}},Facts.ranking(Source.cyclic_super(),ranked),{==})))

# [proof->req~clafer-input-wellformedness~1]
def primitive_fields(fields:
    {Some{Context.DeclId{0n}} == Some{Context.DeclId{0n}} : Maybe<&2,Context.DeclId>} &
    ({Syntax.SetReference{Context.DeclId{2n}} == Syntax.BasicReference{} : Syntax.Reference} &
     ({None{} == None{} : Maybe<&2,Context.DeclId>} & Name.Same(Name.Name{"int",{==}},Syntax.primitive_name(Syntax.IntDomain{}))))) -> Empty:
  match fields:
    case (parent,(reference,rest)):
      Logic.false_true(Equal.cong(Syntax.Reference,Bool,x => Kinds.is_basic(Syntax.kind(x)),Syntax.SetReference{Context.DeclId{2n}},Syntax.BasicReference{},reference))

def missing(+ast: Traversal.AST,absent: @+i: Occurrence.At(ast) -> {Nat.is_eq(Context.decl_value(Occurrence.id(ast,i)),99n) == False{} : Bool},known: Occurrence.Known(ast,Context.DeclId{99n})) -> Empty:
  match known:
    case (i,same):
      +i: Occurrence.At(ast) = i
      Logic.false_true(Equal.trans(Bool,False{},Nat.is_eq(Context.decl_value(Occurrence.id(ast,i)),99n),True{},
        Equal.sym(Bool,Nat.is_eq(Context.decl_value(Occurrence.id(ast,i)),99n),False{},absent(i)),
        Equal.cong(Context.DeclId,Bool,x => Nat.is_eq(Context.decl_value(x),99n),Occurrence.id(ast,i),Context.DeclId{99n},same)))

def bad_scope_missing(+i: Occurrence.At(Source.bad_scope())) -> {Nat.is_eq(Context.decl_value(Occurrence.id(Source.bad_scope(),i)),99n) == False{} : Bool}:
  match i:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{i1}:
      match i1:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{i2}:
          match i2:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{i3}:
              match i3:
                case Index.ZeroIndex{}: {==}
                case Index.NextIndex{i4}:
                  match i4:
                    case Index.ZeroIndex{}: {==}
                    case Index.NextIndex{i5}:
                      match i5:
                        case Index.ZeroIndex{}: {==}
                        case Index.NextIndex{i6}:
                          match i6:
                            case Index.ZeroIndex{}: {==}
                            case Index.NextIndex{i7}:
                              match i7:
                                case Index.ZeroIndex{}: {==}
                                case Index.NextIndex{i8}:
                                  match i8:
                                    case Index.ZeroIndex{}: {==}
                                    case Index.NextIndex{i9}:
                                      match i9:

def bad_domain_missing(+i: Occurrence.At(Source.bad_domain())) -> {Nat.is_eq(Context.decl_value(Occurrence.id(Source.bad_domain(),i)),99n) == False{} : Bool}:
  match i:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{i1}:
      match i1:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{i2}:
          match i2:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{i3}:
              match i3:
                case Index.ZeroIndex{}: {==}
                case Index.NextIndex{i4}:
                  match i4:
                    case Index.ZeroIndex{}: {==}
                    case Index.NextIndex{i5}:
                      match i5:
                        case Index.ZeroIndex{}: {==}
                        case Index.NextIndex{i6}:
                          match i6:
                            case Index.ZeroIndex{}: {==}
                            case Index.NextIndex{i7}:
                              match i7:
                                case Index.ZeroIndex{}: {==}
                                case Index.NextIndex{i8}:
                                  match i8:
                                    case Index.ZeroIndex{}: {==}
                                    case Index.NextIndex{i9}:
                                      match i9:

# [proof->req~clafer-constraint-boundary~1]
# [proof->req~clafer-input-wellformedness~1]
def bad_scope_fields(fields: {Context.DeclId{2n} == Context.DeclId{2n} : Context.DeclId} & Resolution.Resolved(value => Occurrence.Known(Source.bad_scope(),value),Source.boundary([Context.DeclId{99n}],[Context.DeclId{3n},Context.DeclId{3n}]))) -> Empty:
  match fields:
    case (context,resolved):
      missing(Source.bad_scope(),bad_scope_missing,
        Resolution.scope_known(value => Occurrence.Known(Source.bad_scope(),value),Source.boundary([Context.DeclId{99n}],[Context.DeclId{3n},Context.DeclId{3n}]),Index.ZeroIndex{},resolved))

# [proof->req~clafer-constraint-boundary~1]
# [proof->req~clafer-input-wellformedness~1]
def bad_domain_fields(fields: {Context.DeclId{2n} == Context.DeclId{2n} : Context.DeclId} & Resolution.Resolved(value => Occurrence.Known(Source.bad_domain(),value),Source.boundary([Context.DeclId{3n},Context.DeclId{3n},Context.DeclId{4n}],[Context.DeclId{99n}]))) -> Empty:
  match fields:
    case (context,resolved):
      missing(Source.bad_domain(),bad_domain_missing,
        Resolution.domain_known(value => Occurrence.Known(Source.bad_domain(),value),Source.boundary([Context.DeclId{3n},Context.DeclId{3n},Context.DeclId{4n}],[Context.DeclId{99n}]),Index.ZeroIndex{},Index.ZeroIndex{},resolved))

# The actual single-field mutation: all nine containment positions remain.
# [proof->req~clafer-input-wellformedness~1]
def candidate_duplicate_unique(unique: Lists.Nodup(Context.DeclId,Occurrence.ids(Traversal.ast_entries(Source.sample(3n))))) -> Empty:
  match unique:
    case (root,(primitive,(first,rest))): first(Inl{{==}})

# [proof->req~clafer-input-wellformedness~1]
def duplicate(valid: Input.WellFormed<Source.duplicate()>) -> Empty:
  duplicate_unique(Project.unique_ids(Source.duplicate(),valid))

# [proof->req~clafer-input-wellformedness~1]
def candidate_duplicate(valid: Input.WellFormed<Source.sample(3n)>) -> Empty:
  candidate_duplicate_unique(Project.unique_ids(Source.sample(3n),valid))

# [proof->req~clafer-input-wellformedness~1]
def bad_primitive(valid: Input.WellFormed<Source.bad_primitive()>) -> Empty:
  primitive_fields(Project.primitive_shape(Source.bad_primitive(),valid,Index.NextIndex{Index.ZeroIndex{}},Syntax.IntDomain{},{==}))

# [proof->req~clafer-input-wellformedness~1]
def bad_scope(valid: Input.WellFormed<Source.bad_scope()>) -> Empty:
  bad_scope_fields(Project.constraints_resolved(Source.bad_scope(),valid,Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}},Index.ZeroIndex{}))

# [proof->req~clafer-input-wellformedness~1]
def bad_domain(valid: Input.WellFormed<Source.bad_domain()>) -> Empty:
  bad_domain_fields(Project.constraints_resolved(Source.bad_domain(),valid,Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}},Index.ZeroIndex{}))
