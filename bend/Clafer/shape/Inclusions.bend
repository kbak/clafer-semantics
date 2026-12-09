import Base
import ./Recipe.bend as Recipe
import ./Shared.bend as Shared
import ./Realization.bend as Realization
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/structure/Arrow.bend as Arrow
import ../../FormalCD/structure/Raw.bend as Raw
import ../../FormalCD/structure/Supported.bend as Supported
import ../../FormalCD/vocabulary/Code.bend as Vocabulary

# Both endpoint actions are full graph vertex mappings. An inclusion is an
# actual target arrow with exactly these endpoints and the inclusion mode.
def Incidence(-V: Data,-E: Data,+sub: Recipe.Code,+sup: Recipe.Code,
    target: Graph.Shape<V,E>,first: Graph.Code<Recipe.Classes(sub),Recipe.Maps(sub),V,E>,
    second: Graph.Code<Recipe.Classes(sup),Recipe.Maps(sup),V,E>,-role: Shared.Class(sub,sup),-edge: E) -> Type:
  match target first second:
    case Graph.Shape{Fn.Code{source},Fn.Code{target}} Graph.Code{Fn.Code{fv},fe} Graph.Code{Fn.Code{gv},ge}:
      {source(edge) == fv(Shared.subclass(sub,sup,role)) : V} &
      {target(edge) == gv(Shared.superclass(sub,sup,role)) : V}

# [impl->req~clafer-individual-shapes~1]
def Valid(-V: Data,-E: Data,-Id: Data,+sub: Recipe.Code,+sup: Recipe.Code,+target: Graph.Shape<V,E>,+metadata: Metadata.Code<V,E,Id>,
    +first: Graph.Code<Recipe.Classes(sub),Recipe.Maps(sub),V,E>,+second: Graph.Code<Recipe.Classes(sup),Recipe.Maps(sup),V,E>,
    +maps: Fn.Code<Shared.Class(sub,sup),E>) -> Type:
  @+role: Shared.Class(sub,sup) -> &edge: E ->
    (Fn.At(Shared.Class(sub,sup),E,maps,role,edge) &
      (Incidence(V,E,sub,sup,target,first,second,role,edge) & Metadata.ModeAt(V,E,Id,metadata,edge,Metadata.Inclusion{})))

type Inclusions<-V: Data,-E: Data,-Id: Data,-sub: Recipe.Code,-sup: Recipe.Code,-target: Graph.Shape<V,E>,-metadata: Metadata.Code<V,E,Id>,
    -first: Graph.Code<Recipe.Classes(sub),Recipe.Maps(sub),V,E>,-second: Graph.Code<Recipe.Classes(sup),Recipe.Maps(sup),V,E>> is Type:
  Inclusions{+maps: Fn.Code<Shared.Class(sub,sup),E>,valid: Valid(V,E,Id,sub,sup,target,metadata,first,second,maps)}

# No super supplies no inclusion family. A selected super supplies an actual
# realization and every shared role; in particular the head role is present.
# [impl->req~clafer-individual-shapes~1]
def Optional(-V: Data,-E: Data,-Id: Data,+sub: Recipe.Code,+target: Graph.Shape<V,E>,+metadata: Metadata.Code<V,E,Id>,
    +first: Graph.Code<Recipe.Classes(sub),Recipe.Maps(sub),V,E>,super: Maybe<&2,Recipe.Code>) -> Type:
  match super:
    case None{}: Unit
    case Some{sup}:
      &second: Graph.Code<Recipe.Classes(sup),Recipe.Maps(sup),V,E> ->
        (Realization.Valid(V,E,Id,sup,target,metadata,second) & Inclusions<V,E,Id,sub,sup,target,metadata,first,second>)

# [proof->req~clafer-individual-shapes~1]
def no_super(-V: Data,-E: Data,-Id: Data,+sub: Recipe.Code,+target: Graph.Shape<V,E>,+metadata: Metadata.Code<V,E,Id>,
    +first: Graph.Code<Recipe.Classes(sub),Recipe.Maps(sub),V,E>) -> Optional(V,E,Id,sub,target,metadata,first,None{}):
  Unit{}

# Derive the actual full unary inclusion declaration from the target's existing
# default obligation. No new declaration is inserted into the target.
# [proof->req~clafer-individual-shapes~1]
def declared_at(-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,
    -arity: @p: S -> Graph.Shape<A(p),R(p)>,-include: Builtin.Symbol -> S,
    -V: Data,-E: Data,-Id: Data,-vocabulary: Vocabulary.Code<S,A,R,include>,
    +target: Graph.Shape<V,E>,-P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,+metadata: Metadata.Code<V,E,Id>,
    defaults: Raw.Defaults<S,A,R,arity,include,V,E,Id,vocabulary,target,P,metadata>,
    +edge: E,mode: Metadata.ModeAt(V,E,Id,metadata,edge,Metadata.Inclusion{})) ->
    Diagram.Declared(S,A,R,arity,V,E,target,P,include(Builtin.Inclusion{}),Arrow.inclusion(S,A,R,include,V,E,vocabulary,target,edge)):
  match defaults:
    case Raw.Defaults{inclusion,ordinary}: inclusion(edge,mode)

def declared_packet(-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,
    -arity: @p: S -> Graph.Shape<A(p),R(p)>,-include: Builtin.Symbol -> S,
    -V: Data,-E: Data,-Id: Data,-vocabulary: Vocabulary.Code<S,A,R,include>,
    +sub: Recipe.Code,+sup: Recipe.Code,+target: Graph.Shape<V,E>,-P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,+metadata: Metadata.Code<V,E,Id>,
    +first: Graph.Code<Recipe.Classes(sub),Recipe.Maps(sub),V,E>,+second: Graph.Code<Recipe.Classes(sup),Recipe.Maps(sup),V,E>,
    +maps: Fn.Code<Shared.Class(sub,sup),E>,+role: Shared.Class(sub,sup),
    defaults: Raw.Defaults<S,A,R,arity,include,V,E,Id,vocabulary,target,P,metadata>,
    +edge: E,packet: Fn.At(Shared.Class(sub,sup),E,maps,role,edge) &
      (Incidence(V,E,sub,sup,target,first,second,role,edge) & Metadata.ModeAt(V,E,Id,metadata,edge,Metadata.Inclusion{}))) ->
    Fn.At(Shared.Class(sub,sup),E,maps,role,edge) &
      Diagram.Declared(S,A,R,arity,V,E,target,P,include(Builtin.Inclusion{}),Arrow.inclusion(S,A,R,include,V,E,vocabulary,target,edge)):
  match packet:
    case (same,(ends,mode)):
      (same,declared_at(S,A,R,arity,include,V,E,Id,vocabulary,target,P,metadata,defaults,edge,mode))

def declared_result(-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,
    -arity: @p: S -> Graph.Shape<A(p),R(p)>,-include: Builtin.Symbol -> S,
    -V: Data,-E: Data,-Id: Data,-vocabulary: Vocabulary.Code<S,A,R,include>,
    +sub: Recipe.Code,+sup: Recipe.Code,+target: Graph.Shape<V,E>,-P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,+metadata: Metadata.Code<V,E,Id>,
    +first: Graph.Code<Recipe.Classes(sub),Recipe.Maps(sub),V,E>,+second: Graph.Code<Recipe.Classes(sup),Recipe.Maps(sup),V,E>,
    +maps: Fn.Code<Shared.Class(sub,sup),E>,+role: Shared.Class(sub,sup),
    defaults: Raw.Defaults<S,A,R,arity,include,V,E,Id,vocabulary,target,P,metadata>,
    result: &edge: E -> (Fn.At(Shared.Class(sub,sup),E,maps,role,edge) &
      (Incidence(V,E,sub,sup,target,first,second,role,edge) & Metadata.ModeAt(V,E,Id,metadata,edge,Metadata.Inclusion{})))) ->
    &edge: E -> (Fn.At(Shared.Class(sub,sup),E,maps,role,edge) &
      Diagram.Declared(S,A,R,arity,V,E,target,P,include(Builtin.Inclusion{}),Arrow.inclusion(S,A,R,include,V,E,vocabulary,target,edge))):
  match result:
    case (+edge,packet):
      (edge,declared_packet(S,A,R,arity,include,V,E,Id,vocabulary,sub,sup,target,P,metadata,first,second,maps,role,defaults,edge,packet))

# [proof->req~clafer-individual-shapes~1]
def declared(-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,
    -arity: @p: S -> Graph.Shape<A(p),R(p)>,-include: Builtin.Symbol -> S,
    -V: Data,-E: Data,-Id: Data,-vocabulary: Vocabulary.Code<S,A,R,include>,
    +sub: Recipe.Code,+sup: Recipe.Code,+target: Graph.Shape<V,E>,-P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,+metadata: Metadata.Code<V,E,Id>,
    +first: Graph.Code<Recipe.Classes(sub),Recipe.Maps(sub),V,E>,+second: Graph.Code<Recipe.Classes(sup),Recipe.Maps(sup),V,E>,
    +maps: Fn.Code<Shared.Class(sub,sup),E>,+role: Shared.Class(sub,sup),
    defaults: Raw.Defaults<S,A,R,arity,include,V,E,Id,vocabulary,target,P,metadata>,
    inclusions: Valid(V,E,Id,sub,sup,target,metadata,first,second,maps)) ->
    &edge: E -> (Fn.At(Shared.Class(sub,sup),E,maps,role,edge) &
      Diagram.Declared(S,A,R,arity,V,E,target,P,include(Builtin.Inclusion{}),Arrow.inclusion(S,A,R,include,V,E,vocabulary,target,edge))):
  declared_result(S,A,R,arity,include,V,E,Id,vocabulary,sub,sup,target,P,metadata,first,second,maps,role,defaults,inclusions(role))

# Public families are indexed by actual certified realizations. The lower
# fixed-code predicates above remain useful algebraic components only.
# [impl->req~clafer-individual-shapes~1]
def Between(-V: Data,-E: Data,-Id: Data,+sub: Recipe.Code,+sup: Recipe.Code,+target: Graph.Shape<V,E>,+metadata: Metadata.Code<V,E,Id>,
    first: Realization.Realization<V,E,Id,sub,target,metadata>,second: Realization.Realization<V,E,Id,sup,target,metadata>) -> Type:
  match first second:
    case Realization.Realization{a,va} Realization.Realization{b,vb}:
      Inclusions<V,E,Id,sub,sup,target,metadata,a,b>

# [impl->req~clafer-individual-shapes~1]
def OptionalRealized(-V: Data,-E: Data,-Id: Data,+sub: Recipe.Code,+target: Graph.Shape<V,E>,+metadata: Metadata.Code<V,E,Id>,
    first: Realization.Realization<V,E,Id,sub,target,metadata>,super: Maybe<&2,Recipe.Code>) -> Type:
  match first:
    case Realization.Realization{binding,valid}: Optional(V,E,Id,sub,target,metadata,binding,super)

# [proof->req~clafer-individual-shapes~1]
def no_super_realized(-V: Data,-E: Data,-Id: Data,+sub: Recipe.Code,+target: Graph.Shape<V,E>,+metadata: Metadata.Code<V,E,Id>,
    first: Realization.Realization<V,E,Id,sub,target,metadata>) -> OptionalRealized(V,E,Id,sub,target,metadata,first,None{}):
  match first:
    case Realization.Realization{binding,valid}: Unit{}

# Actual raw-CD wrappers retain the same object, effective bank and metadata.
def ForRaw(-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,-V: Data,-E: Data,-Id: Data,+sub: Recipe.Code,+sup: Recipe.Code,
    raw: Raw.Raw<S,A,R,V,E,Id>,first: Realization.ForRaw(S,A,R,V,E,Id,sub,raw),second: Realization.ForRaw(S,A,R,V,E,Id,sup,raw)) -> Type:
  match raw:
    case Raw.Raw{Diagram.Object{shape,live,P,respects},metadata}: Between(V,E,Id,sub,sup,shape,metadata,first,second)

def OptionalForRaw(-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,-V: Data,-E: Data,-Id: Data,+sub: Recipe.Code,
    raw: Raw.Raw<S,A,R,V,E,Id>,first: Realization.ForRaw(S,A,R,V,E,Id,sub,raw),super: Maybe<&2,Recipe.Code>) -> Type:
  match raw:
    case Raw.Raw{Diagram.Object{shape,live,P,respects},metadata}: OptionalRealized(V,E,Id,sub,shape,metadata,first,super)

def selected(-V: Data,-E: Data,-Id: Data,+sub: Recipe.Code,+sup: Recipe.Code,+target: Graph.Shape<V,E>,+metadata: Metadata.Code<V,E,Id>,
    first: Realization.Realization<V,E,Id,sub,target,metadata>,second: Realization.Realization<V,E,Id,sup,target,metadata>,
    inclusions: Between(V,E,Id,sub,sup,target,metadata,first,second)) -> Fn.Code<Shared.Class(sub,sup),E>:
  match first second:
    case Realization.Realization{a,va} Realization.Realization{b,vb}:
      match inclusions:
        case Inclusions{maps,valid}: maps

def declared_for_realizations(-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,
    -arity: @p: S -> Graph.Shape<A(p),R(p)>,-include: Builtin.Symbol -> S,
    -V: Data,-E: Data,-Id: Data,-vocabulary: Vocabulary.Code<S,A,R,include>,
    +sub: Recipe.Code,+sup: Recipe.Code,+target: Graph.Shape<V,E>,-P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,+metadata: Metadata.Code<V,E,Id>,
    first: Realization.Realization<V,E,Id,sub,target,metadata>,second: Realization.Realization<V,E,Id,sup,target,metadata>,
    defaults: Raw.Defaults<S,A,R,arity,include,V,E,Id,vocabulary,target,P,metadata>,
    inclusions: Between(V,E,Id,sub,sup,target,metadata,first,second),+role: Shared.Class(sub,sup)) ->
    &edge: E -> (Fn.At(Shared.Class(sub,sup),E,selected(V,E,Id,sub,sup,target,metadata,first,second,inclusions),role,edge) &
      Diagram.Declared(S,A,R,arity,V,E,target,P,include(Builtin.Inclusion{}),Arrow.inclusion(S,A,R,include,V,E,vocabulary,target,edge))):
  match first second:
    case Realization.Realization{a,va} Realization.Realization{b,vb}:
      match inclusions:
        case Inclusions{maps,valid}:
          declared(S,A,R,arity,include,V,E,Id,vocabulary,sub,sup,target,P,metadata,a,b,maps,role,defaults,valid)

# Project the fixed inclusion description from the actual target and certified
# realizations. The later declaration law retains this very edge action.
def selected_in_raw(-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,-V: Data,-E: Data,-Id: Data,+sub: Recipe.Code,+sup: Recipe.Code,
    raw: Raw.Raw<S,A,R,V,E,Id>,first: Realization.ForRaw(S,A,R,V,E,Id,sub,raw),second: Realization.ForRaw(S,A,R,V,E,Id,sup,raw),
    inclusions: ForRaw(S,A,R,V,E,Id,sub,sup,raw,first,second)) -> Fn.Code<Shared.Class(sub,sup),E>:
  match raw:
    case Raw.Raw{Diagram.Object{shape,live,P,respects},metadata}: selected(V,E,Id,sub,sup,shape,metadata,first,second,inclusions)

def DeclaredInRaw(-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,
    -arity: @p: S -> Graph.Shape<A(p),R(p)>,-include: Builtin.Symbol -> S,
    -V: Data,-E: Data,-Id: Data,-vocabulary: Vocabulary.Code<S,A,R,include>,+sub: Recipe.Code,+sup: Recipe.Code,
    +maps: Fn.Code<Shared.Class(sub,sup),E>,-role: Shared.Class(sub,sup),raw: Raw.Raw<S,A,R,V,E,Id>) -> Type:
  match raw:
    case Raw.Raw{Diagram.Object{shape,live,P,respects},metadata}:
      &edge: E -> (Fn.At(Shared.Class(sub,sup),E,maps,role,edge) &
        Diagram.Declared(S,A,R,arity,V,E,shape,P,include(Builtin.Inclusion{}),Arrow.inclusion(S,A,R,include,V,E,vocabulary,shape,edge)))

# [proof->req~clafer-individual-shapes~1]
def declared_raw(-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,
    -arity: @p: S -> Graph.Shape<A(p),R(p)>,-include: Builtin.Symbol -> S,
    -V: Data,-E: Data,-Id: Data,-registry: Metadata.Registry<Id>,-vocabulary: Vocabulary.Code<S,A,R,include>,+sub: Recipe.Code,+sup: Recipe.Code,
    raw: Raw.Raw<S,A,R,V,E,Id>,first: Realization.ForRaw(S,A,R,V,E,Id,sub,raw),second: Realization.ForRaw(S,A,R,V,E,Id,sup,raw),
    well_formed: Raw.WellFormed(S,A,R,arity,include,V,E,Id,registry,vocabulary,raw),
    inclusions: ForRaw(S,A,R,V,E,Id,sub,sup,raw,first,second),+role: Shared.Class(sub,sup)) ->
    DeclaredInRaw(S,A,R,arity,include,V,E,Id,vocabulary,sub,sup,selected_in_raw(S,A,R,V,E,Id,sub,sup,raw,first,second,inclusions),role,raw):
  match raw:
    case Raw.Raw{Diagram.Object{shape,live,P,respects},metadata}:
      match well_formed:
        case (naming,defaults): declared_for_realizations(S,A,R,arity,include,V,E,Id,vocabulary,sub,sup,shape,P,metadata,first,second,defaults,inclusions,role)

# Supported target wrappers retain the vocabulary certificate and actual
# FormalCD well-formedness, instead of reconstructing a target from metadata.
def ForSupported(-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,
    -arity: @p: S -> Graph.Shape<A(p),R(p)>,-include: Builtin.Symbol -> S,
    -V: Data,-E: Data,-Id: Data,-registry: Metadata.Registry<Id>,-vocabulary: Vocabulary.Code<S,A,R,include>,+sub: Recipe.Code,+sup: Recipe.Code,
    cd: Supported.CD<S,A,R,arity,include,V,E,Id,registry,vocabulary>,
    first: Realization.ForSupported(S,A,R,arity,include,V,E,Id,registry,vocabulary,sub,cd),
    second: Realization.ForSupported(S,A,R,arity,include,V,E,Id,registry,vocabulary,sup,cd)) -> Type:
  match cd:
    case Supported.Supported{supported,Raw.CD{raw,well_formed}}: ForRaw(S,A,R,V,E,Id,sub,sup,raw,first,second)

def selected_in_supported(-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,
    -arity: @p: S -> Graph.Shape<A(p),R(p)>,-include: Builtin.Symbol -> S,
    -V: Data,-E: Data,-Id: Data,-registry: Metadata.Registry<Id>,-vocabulary: Vocabulary.Code<S,A,R,include>,+sub: Recipe.Code,+sup: Recipe.Code,
    cd: Supported.CD<S,A,R,arity,include,V,E,Id,registry,vocabulary>,
    first: Realization.ForSupported(S,A,R,arity,include,V,E,Id,registry,vocabulary,sub,cd),
    second: Realization.ForSupported(S,A,R,arity,include,V,E,Id,registry,vocabulary,sup,cd),
    inclusions: ForSupported(S,A,R,arity,include,V,E,Id,registry,vocabulary,sub,sup,cd,first,second)) -> Fn.Code<Shared.Class(sub,sup),E>:
  match cd:
    case Supported.Supported{supported,Raw.CD{raw,well_formed}}: selected_in_raw(S,A,R,V,E,Id,sub,sup,raw,first,second,inclusions)

# [proof->req~clafer-individual-shapes~1]
def declared_supported(-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,
    -arity: @p: S -> Graph.Shape<A(p),R(p)>,-include: Builtin.Symbol -> S,
    -V: Data,-E: Data,-Id: Data,-registry: Metadata.Registry<Id>,-vocabulary: Vocabulary.Code<S,A,R,include>,+sub: Recipe.Code,+sup: Recipe.Code,
    cd: Supported.CD<S,A,R,arity,include,V,E,Id,registry,vocabulary>,
    first: Realization.ForSupported(S,A,R,arity,include,V,E,Id,registry,vocabulary,sub,cd),
    second: Realization.ForSupported(S,A,R,arity,include,V,E,Id,registry,vocabulary,sup,cd),
    inclusions: ForSupported(S,A,R,arity,include,V,E,Id,registry,vocabulary,sub,sup,cd,first,second),+role: Shared.Class(sub,sup)) ->
    DeclaredInRaw(S,A,R,arity,include,V,E,Id,vocabulary,sub,sup,
      selected_in_supported(S,A,R,arity,include,V,E,Id,registry,vocabulary,sub,sup,cd,first,second,inclusions),role,
      Supported.forget(S,A,R,arity,include,V,E,Id,registry,vocabulary,cd)):
  match cd:
    case Supported.Supported{supported,Raw.CD{raw,well_formed}}:
      declared_raw(S,A,R,arity,include,V,E,Id,registry,vocabulary,sub,sup,raw,first,second,well_formed,inclusions,role)

# [proof->req~clafer-individual-shapes~1]
def with_super(-V: Data,-E: Data,-Id: Data,+sub: Recipe.Code,+sup: Recipe.Code,+target: Graph.Shape<V,E>,+metadata: Metadata.Code<V,E,Id>,
    first: Realization.Realization<V,E,Id,sub,target,metadata>,second: Realization.Realization<V,E,Id,sup,target,metadata>,
    inclusions: Between(V,E,Id,sub,sup,target,metadata,first,second)) -> OptionalRealized(V,E,Id,sub,target,metadata,first,Some{sup}):
  match first second:
    case Realization.Realization{a,va} Realization.Realization{b,vb}: (b,(vb,inclusions))
