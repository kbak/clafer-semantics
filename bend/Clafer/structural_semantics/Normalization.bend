import Base
import ./Core.bend as Core
import ./Structural.bend as Structural
import ./Interpret.bend as Interpret
import ./Bridge.bend as Bridge
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../shape/Roles.bend as ShapeRoles
import ../shape/Slots.bend as Slots
import ../mcs_family/Reference.bend as FamilyRef
import ../mcs_family/Family.bend as Family
import ../mcs_family/Shared.bend as Shared
import ../mcs_family/Occurrence.bend as FamOcc
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/Canonical.bend as Canonical
import ../shape_diagram/Bindings.bend as ShapeBindings
import ../compile_local/Id.bend as LocalId
import ../compile_local/Bank.bend as LocalBank
import ../../FormalCD/structure/Arrow.bend as SchemaArrow
import ../../FormalCD/vocabulary/Builtins.bend as Builtins
import ../../FormalCD/disciplines/Envelope.bend as Envelope
import ../../FormalCD/disciplines/FormulaSatisfaction.bend as FormulaSatisfaction
import ../../FormalCD/reification/BooleanPaths.bend as Boolean
import ../../FormalCD/canonical_reflection/KeyCast.bend as KeyCast
import ../../FormalCD/canonical_reflection/KeyReflection.bend as KeyReflection
import ../../FormalCD/canonical_restrictions/Pair.bend as PairPacket
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Binding
import ../../DPGraph/admitted/Pair.bend as Pair
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/bagkeys/Members.bend as OutMembers
import ../../DPGraph/bagkeys/Transport.bend as BagKeyTransport
import ../../DPGraph/inclusion/Ambient.bend as Ambient
import ../../DPGraph/inclusion/Inclusion.bend as LawInclusion
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../../DPGraph/isomorphism/Iso.bend as Iso
import ../../DPGraph/isomorphism/Unary.bend as IsoUnary
import ../../DPGraph/multiplicity/Batch.bend as Batch
import ../../DPGraph/multiplicity/BatchedIso.bend as BatchedIso
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/multiplicity/Meaning.bend as Multiplicity
import ../../DPGraph/multiplicity/Range.bend as Range
import ../../DPGraph/multiplicity/Transport.bend as MultTransport
import ../../DPGraph/navigation/InclusionNormalization.bend as InclNorm
import ../../DPGraph/navigation/OneSpan.bend as OneSpan
import ../../DPGraph/pathpredicates/Composition.bend as Composition
import ../../DPGraph/pathpredicates/Inverse.bend as InvIso
import ../../DPGraph/pathpredicates/Meaning.bend as Path
import ../../DPGraph/predicates/Unary.bend as Unary
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/support/Core.bend as Key

# SoSyM B.1–B.5 and §6.2.4–5; Clafer.Semantics.Normalization (SpanModel):
# Normalizing an arbitrary admitted model g of the selected local formula bank
# into a relational Structural.Configuration<n,U> with head/deref/parent/target/
# inherited span isomorphisms, local_conditions, and normalize_satisfies.

# ============================================================================
# Section 1: Empty Arrow, Cast Spans & Aligned Arrow Isomorphism
# ============================================================================

def empty_span(-A: Data, -B: Data) -> Raw.Code<A,B,Empty>:
  Raw.Code{Fn.Code{e => Index.absurd(A,e)},Fn.Code{e => Index.absurd(B,e)}}

def empty_key() -> Fn.Code<Empty,Unit>:
  Fn.Code{e => Unit{}}

def empty_arrow(-U: Data, +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>) -> Arrow.Code<U>:
  Arrow.Code{s_v,t_v,Empty,Unit,empty_span(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v)),empty_key()}

def empty_arrow_set_valued(-U: Data, +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>) ->
    Bridge.ArrowSetValued(U,empty_arrow(U,s_v,t_v)):
  bx => by => same =>
    Index.absurd(
      Key.Same(Vertex.Box<Empty>,Vertex.Box<Unit>,Arrow.wrap_key(Empty,Unit,empty_key()),bx,by),
      Vertex.unbox(Empty,bx))

def empty_arrow_key_valid(-U: Data, +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>) ->
    Key.Valid(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
      Vertex.Box<Empty>,Vertex.Box<Unit>,
      Arrow.span(U,empty_arrow(U,s_v,t_v)),
      Arrow.key(U,empty_arrow(U,s_v,t_v))):
  ((bx => Index.absurd(Fn.RealizationAt(Vertex.Box<Empty>,Vertex.Carrier(U,s_v),
      Raw.source(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),Vertex.Box<Empty>,Arrow.span(U,empty_arrow(U,s_v,t_v))),bx),
      Vertex.unbox(Empty,bx)),
    bx => Index.absurd(Fn.RealizationAt(Vertex.Box<Empty>,Vertex.Carrier(U,t_v),
      Raw.target(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),Vertex.Box<Empty>,Arrow.span(U,empty_arrow(U,s_v,t_v))),bx),
      Vertex.unbox(Empty,bx))),
   (bx => (Vertex.Box{Unit{}},{==}),
    bx => by => same =>
      Index.absurd(Ends.Ends<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),Vertex.Box<Empty>,Vertex.Box<Empty>,
        Arrow.span(U,empty_arrow(U,s_v,t_v)),Arrow.span(U,empty_arrow(U,s_v,t_v)),bx,by>,
        Vertex.unbox(Empty,bx))))

def cast_span(-U: Data, +arrow: Arrow.Code<U>, +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>,
    +src_eq: {Arrow.source(U,arrow) == s_v : Vertex.Code<U>},
    +tgt_eq: {Arrow.target(U,arrow) == t_v : Vertex.Code<U>}) ->
    Raw.Code<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),Arrow.Head(U,arrow)>:
  match arrow:
    case Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k}:
      Raw.Code{
        Fn.Code{bx => KeyCast.cast(U,s0,s_v,src_eq,fs(Vertex.unbox(H,bx)))},
        Fn.Code{bx => KeyCast.cast(U,t0,t_v,tgt_eq,ft(Vertex.unbox(H,bx)))}
      }

def cast_span_source_live_step(-U: Data, +s0: Vertex.Code<U>, +s_v: Vertex.Code<U>,
    +src_eq: {s0 == s_v : Vertex.Code<U>}, -H: Data, -fs: H -> Vertex.Carrier(U,s0),
    +bx: Vertex.Box<H>, r: &a0: Vertex.Carrier(U,s0) -> {a0 == fs(Vertex.unbox(H,bx)) : Vertex.Carrier(U,s0)}) ->
    (&a: Vertex.Carrier(U,s_v) -> {a == KeyCast.cast(U,s0,s_v,src_eq,fs(Vertex.unbox(H,bx))) : Vertex.Carrier(U,s_v)}):
  match r:
    case (+a0,ha0):
      (KeyCast.cast(U,s0,s_v,src_eq,a0),
       Equal.cong(Vertex.Carrier(U,s0),Vertex.Carrier(U,s_v),z => KeyCast.cast(U,s0,s_v,src_eq,z),
         a0,fs(Vertex.unbox(H,bx)),ha0))

def cast_span_source_live(-U: Data, +arrow: Arrow.Code<U>, +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>,
    +src_eq: {Arrow.source(U,arrow) == s_v : Vertex.Code<U>},
    +tgt_eq: {Arrow.target(U,arrow) == t_v : Vertex.Code<U>},
    avalid: Arrow.Valid(U,arrow)) ->
    Fn.Realizes(Arrow.Head(U,arrow),Vertex.Carrier(U,s_v),
      Raw.source(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),Arrow.Head(U,arrow),
        cast_span(U,arrow,s_v,t_v,src_eq,tgt_eq))):
  match arrow:
    case Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k}:
      match avalid:
        case ((vs,vt),((slive,tlive),(klive,resp))):
          bx => cast_span_source_live_step(U,s0,s_v,src_eq,H,fs,bx,slive(bx))

def cast_span_target_live(-U: Data, +arrow: Arrow.Code<U>, +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>,
    +src_eq: {Arrow.source(U,arrow) == s_v : Vertex.Code<U>},
    +tgt_eq: {Arrow.target(U,arrow) == t_v : Vertex.Code<U>},
    avalid: Arrow.Valid(U,arrow)) ->
    Fn.Realizes(Arrow.Head(U,arrow),Vertex.Carrier(U,t_v),
      Raw.target(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),Arrow.Head(U,arrow),
        cast_span(U,arrow,s_v,t_v,src_eq,tgt_eq))):
  match arrow:
    case Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k}:
      match avalid:
        case ((vs,vt),((slive,tlive),(klive,resp))):
          bx => cast_span_source_live_step(U,t0,t_v,tgt_eq,H,ft,bx,tlive(bx))

def cast_span_raw_valid(-U: Data, +arrow: Arrow.Code<U>, +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>,
    +src_eq: {Arrow.source(U,arrow) == s_v : Vertex.Code<U>},
    +tgt_eq: {Arrow.target(U,arrow) == t_v : Vertex.Code<U>},
    avalid: Arrow.Valid(U,arrow)) ->
    Raw.Valid(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),Arrow.Head(U,arrow),
      cast_span(U,arrow,s_v,t_v,src_eq,tgt_eq)):
  match arrow:
    case Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k}:
      match avalid:
        case ((vs,vt),((slive,tlive),(klive,resp))):
          (bx => cast_span_source_live_step(U,s0,s_v,src_eq,H,fs,bx,slive(bx)),
           bx => cast_span_source_live_step(U,t0,t_v,tgt_eq,H,ft,bx,tlive(bx)))

def cast_span_respect_at(-U: Data, +s0: Vertex.Code<U>, +t0: Vertex.Code<U>,
    +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>, -H: Data,
    -fs: H -> Vertex.Carrier(U,s0), -ft: H -> Vertex.Carrier(U,t0),
    +src_eq: {s0 == s_v : Vertex.Code<U>}, +tgt_eq: {t0 == t_v : Vertex.Code<U>},
    -bx: Vertex.Box<H>, -by: Vertex.Box<H>,
    ends0: Ends.Ends<Vertex.Carrier(U,s0),Vertex.Carrier(U,t0),Vertex.Box<H>,Vertex.Box<H>,
      Raw.Code{Fn.Code{x => fs(Vertex.unbox(H,x))},Fn.Code{x => ft(Vertex.unbox(H,x))}},
      Raw.Code{Fn.Code{x => fs(Vertex.unbox(H,x))},Fn.Code{x => ft(Vertex.unbox(H,x))}},bx,by>) ->
    Ends.Ends<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),Vertex.Box<H>,Vertex.Box<H>,
      Raw.Code{Fn.Code{x => KeyCast.cast(U,s0,s_v,src_eq,fs(Vertex.unbox(H,x)))},
               Fn.Code{x => KeyCast.cast(U,t0,t_v,tgt_eq,ft(Vertex.unbox(H,x)))}},
      Raw.Code{Fn.Code{x => KeyCast.cast(U,s0,s_v,src_eq,fs(Vertex.unbox(H,x)))},
               Fn.Code{x => KeyCast.cast(U,t0,t_v,tgt_eq,ft(Vertex.unbox(H,x)))}},bx,by>:
  match ends0:
    case Ends.Ends{es0,et0}:
      Ends.Ends{
        Equal.cong(Vertex.Carrier(U,s0),Vertex.Carrier(U,s_v),z => KeyCast.cast(U,s0,s_v,src_eq,z),
          fs(Vertex.unbox(H,bx)),fs(Vertex.unbox(H,by)),es0),
        Equal.cong(Vertex.Carrier(U,t0),Vertex.Carrier(U,t_v),z => KeyCast.cast(U,t0,t_v,tgt_eq,z),
          ft(Vertex.unbox(H,bx)),ft(Vertex.unbox(H,by)),et0)
      }

def cast_span_respect(-U: Data, +arrow: Arrow.Code<U>, +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>,
    +src_eq: {Arrow.source(U,arrow) == s_v : Vertex.Code<U>},
    +tgt_eq: {Arrow.target(U,arrow) == t_v : Vertex.Code<U>},
    avalid: Arrow.Valid(U,arrow)) ->
    Key.Respect(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
      Arrow.Head(U,arrow),Arrow.Identity(U,arrow),
      cast_span(U,arrow,s_v,t_v,src_eq,tgt_eq),Arrow.key(U,arrow)):
  match arrow:
    case Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k}:
      match avalid:
        case ((vs,vt),((slive,tlive),(klive,resp))):
          bx => by => same =>
            cast_span_respect_at(U,s0,t0,s_v,t_v,H,fs,ft,src_eq,tgt_eq,bx,by,resp(bx,by,same))

def uncast_ends_at(-U: Data, +s0: Vertex.Code<U>, +t0: Vertex.Code<U>,
    +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>, -H: Data,
    -fs: H -> Vertex.Carrier(U,s0), -ft: H -> Vertex.Carrier(U,t0),
    +src_eq: {s0 == s_v : Vertex.Code<U>}, +tgt_eq: {t0 == t_v : Vertex.Code<U>},
    -bx: Vertex.Box<H>, -by: Vertex.Box<H>,
    +a1: Vertex.Carrier(U,s0), +a2: Vertex.Carrier(U,s0),
    +ha1: {a1 == fs(Vertex.unbox(H,bx)) : Vertex.Carrier(U,s0)},
    +ha2: {a2 == fs(Vertex.unbox(H,by)) : Vertex.Carrier(U,s0)},
    +b1: Vertex.Carrier(U,t0), +b2: Vertex.Carrier(U,t0),
    +hb1: {b1 == ft(Vertex.unbox(H,bx)) : Vertex.Carrier(U,t0)},
    +hb2: {b2 == ft(Vertex.unbox(H,by)) : Vertex.Carrier(U,t0)},
    ends_c: Ends.Ends<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),Vertex.Box<H>,Vertex.Box<H>,
      Raw.Code{Fn.Code{x => KeyCast.cast(U,s0,s_v,src_eq,fs(Vertex.unbox(H,x)))},
               Fn.Code{x => KeyCast.cast(U,t0,t_v,tgt_eq,ft(Vertex.unbox(H,x)))}},
      Raw.Code{Fn.Code{x => KeyCast.cast(U,s0,s_v,src_eq,fs(Vertex.unbox(H,x)))},
               Fn.Code{x => KeyCast.cast(U,t0,t_v,tgt_eq,ft(Vertex.unbox(H,x)))}},bx,by>) ->
    Ends.Ends<Vertex.Carrier(U,s0),Vertex.Carrier(U,t0),Vertex.Box<H>,Vertex.Box<H>,
      Raw.Code{Fn.Code{x => fs(Vertex.unbox(H,x))},Fn.Code{x => ft(Vertex.unbox(H,x))}},
      Raw.Code{Fn.Code{x => fs(Vertex.unbox(H,x))},Fn.Code{x => ft(Vertex.unbox(H,x))}},bx,by>:
  match ends_c:
    case Ends.Ends{ecs,ect}:
      +ca1_eq: {KeyCast.cast(U,s0,s_v,src_eq,a1) == KeyCast.cast(U,s0,s_v,src_eq,a2) : Vertex.Carrier(U,s_v)} =
        Equal.trans(Vertex.Carrier(U,s_v),
          KeyCast.cast(U,s0,s_v,src_eq,a1),
          KeyCast.cast(U,s0,s_v,src_eq,fs(Vertex.unbox(H,bx))),
          KeyCast.cast(U,s0,s_v,src_eq,a2),
          Equal.cong(Vertex.Carrier(U,s0),Vertex.Carrier(U,s_v),z => KeyCast.cast(U,s0,s_v,src_eq,z),a1,fs(Vertex.unbox(H,bx)),ha1),
          Equal.trans(Vertex.Carrier(U,s_v),
            KeyCast.cast(U,s0,s_v,src_eq,fs(Vertex.unbox(H,bx))),
            KeyCast.cast(U,s0,s_v,src_eq,fs(Vertex.unbox(H,by))),
            KeyCast.cast(U,s0,s_v,src_eq,a2),
            ecs,
            Equal.sym(Vertex.Carrier(U,s_v),KeyCast.cast(U,s0,s_v,src_eq,a2),KeyCast.cast(U,s0,s_v,src_eq,fs(Vertex.unbox(H,by))),
              Equal.cong(Vertex.Carrier(U,s0),Vertex.Carrier(U,s_v),z => KeyCast.cast(U,s0,s_v,src_eq,z),a2,fs(Vertex.unbox(H,by)),ha2))))
      +cb1_eq: {KeyCast.cast(U,t0,t_v,tgt_eq,b1) == KeyCast.cast(U,t0,t_v,tgt_eq,b2) : Vertex.Carrier(U,t_v)} =
        Equal.trans(Vertex.Carrier(U,t_v),
          KeyCast.cast(U,t0,t_v,tgt_eq,b1),
          KeyCast.cast(U,t0,t_v,tgt_eq,ft(Vertex.unbox(H,bx))),
          KeyCast.cast(U,t0,t_v,tgt_eq,b2),
          Equal.cong(Vertex.Carrier(U,t0),Vertex.Carrier(U,t_v),z => KeyCast.cast(U,t0,t_v,tgt_eq,z),b1,ft(Vertex.unbox(H,bx)),hb1),
          Equal.trans(Vertex.Carrier(U,t_v),
            KeyCast.cast(U,t0,t_v,tgt_eq,ft(Vertex.unbox(H,bx))),
            KeyCast.cast(U,t0,t_v,tgt_eq,ft(Vertex.unbox(H,by))),
            KeyCast.cast(U,t0,t_v,tgt_eq,b2),
            ect,
            Equal.sym(Vertex.Carrier(U,t_v),KeyCast.cast(U,t0,t_v,tgt_eq,b2),KeyCast.cast(U,t0,t_v,tgt_eq,ft(Vertex.unbox(H,by))),
              Equal.cong(Vertex.Carrier(U,t0),Vertex.Carrier(U,t_v),z => KeyCast.cast(U,t0,t_v,tgt_eq,z),b2,ft(Vertex.unbox(H,by)),hb2))))
      Ends.Ends{
        Equal.trans(Vertex.Carrier(U,s0),fs(Vertex.unbox(H,bx)),a1,fs(Vertex.unbox(H,by)),
          Equal.sym(Vertex.Carrier(U,s0),a1,fs(Vertex.unbox(H,bx)),ha1),
          Equal.trans(Vertex.Carrier(U,s0),a1,a2,fs(Vertex.unbox(H,by)),
            KeyCast.injective(U,s0,s_v,src_eq,a1,a2)(ca1_eq),ha2)),
        Equal.trans(Vertex.Carrier(U,t0),ft(Vertex.unbox(H,bx)),b1,ft(Vertex.unbox(H,by)),
          Equal.sym(Vertex.Carrier(U,t0),b1,ft(Vertex.unbox(H,bx)),hb1),
          Equal.trans(Vertex.Carrier(U,t0),b1,b2,ft(Vertex.unbox(H,by)),
            KeyCast.injective(U,t0,t_v,tgt_eq,b1,b2)(cb1_eq),hb2))
      }

def uncast_ends_step(-U: Data, +s0: Vertex.Code<U>, +t0: Vertex.Code<U>,
    +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>, -H: Data,
    -fs: H -> Vertex.Carrier(U,s0), -ft: H -> Vertex.Carrier(U,t0),
    +src_eq: {s0 == s_v : Vertex.Code<U>}, +tgt_eq: {t0 == t_v : Vertex.Code<U>},
    -bx: Vertex.Box<H>, -by: Vertex.Box<H>,
    rs1: &a1: Vertex.Carrier(U,s0) -> {a1 == fs(Vertex.unbox(H,bx)) : Vertex.Carrier(U,s0)},
    rs2: &a2: Vertex.Carrier(U,s0) -> {a2 == fs(Vertex.unbox(H,by)) : Vertex.Carrier(U,s0)},
    rt1: &b1: Vertex.Carrier(U,t0) -> {b1 == ft(Vertex.unbox(H,bx)) : Vertex.Carrier(U,t0)},
    rt2: &b2: Vertex.Carrier(U,t0) -> {b2 == ft(Vertex.unbox(H,by)) : Vertex.Carrier(U,t0)},
    ends_c: Ends.Ends<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),Vertex.Box<H>,Vertex.Box<H>,
      Raw.Code{Fn.Code{x => KeyCast.cast(U,s0,s_v,src_eq,fs(Vertex.unbox(H,x)))},
               Fn.Code{x => KeyCast.cast(U,t0,t_v,tgt_eq,ft(Vertex.unbox(H,x)))}},
      Raw.Code{Fn.Code{x => KeyCast.cast(U,s0,s_v,src_eq,fs(Vertex.unbox(H,x)))},
               Fn.Code{x => KeyCast.cast(U,t0,t_v,tgt_eq,ft(Vertex.unbox(H,x)))}},bx,by>) ->
    Ends.Ends<Vertex.Carrier(U,s0),Vertex.Carrier(U,t0),Vertex.Box<H>,Vertex.Box<H>,
      Raw.Code{Fn.Code{x => fs(Vertex.unbox(H,x))},Fn.Code{x => ft(Vertex.unbox(H,x))}},
      Raw.Code{Fn.Code{x => fs(Vertex.unbox(H,x))},Fn.Code{x => ft(Vertex.unbox(H,x))}},bx,by>:
  match rs1:
    case (a1,ha1):
      match rs2:
        case (a2,ha2):
          match rt1:
            case (b1,hb1):
              match rt2:
                case (b2,hb2):
                  uncast_ends_at(U,s0,t0,s_v,t_v,H,fs,ft,src_eq,tgt_eq,bx,by,a1,a2,ha1,ha2,b1,b2,hb1,hb2,ends_c)

def cast_span_set_valued(-U: Data, +arrow: Arrow.Code<U>, +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>,
    +src_eq: {Arrow.source(U,arrow) == s_v : Vertex.Code<U>},
    +tgt_eq: {Arrow.target(U,arrow) == t_v : Vertex.Code<U>},
    avalid1: Arrow.Valid(U,arrow), avalid2: Arrow.Valid(U,arrow),
    sv: Bridge.ArrowSetValued(U,arrow)) ->
    Unary.SetValued(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
      Arrow.Head(U,arrow),Arrow.Identity(U,arrow),
      cast_span(U,arrow,s_v,t_v,src_eq,tgt_eq),Arrow.key(U,arrow)):
  match arrow:
    case Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k}:
      match avalid1:
        case ((vs1,vt1),((sl1,tl1),(kl1,rp1))):
          match avalid2:
            case ((vs2,vt2),((sl2,tl2),(kl2,rp2))):
              bx => by => ends_c =>
                sv(bx,by,uncast_ends_step(U,s0,t0,s_v,t_v,H,fs,ft,src_eq,tgt_eq,bx,by,
                  sl1(bx),sl2(by),tl1(bx),tl2(by),ends_c))

def cast_span_mult_transport_gen(-U: Data, +s0: Vertex.Code<U>, +t0: Vertex.Code<U>,
    -H: Data, -I: Data,
    +q: Raw.Code<Vertex.Carrier(U,s0),Vertex.Carrier(U,t0),H>, +k: Fn.Code<H,I>,
    +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>,
    +src_eq: {s0 == s_v : Vertex.Code<U>}, +tgt_eq: {t0 == t_v : Vertex.Code<U>},
    +rng: Builtin.Range) ->
    Multiplicity.TargetMultiplicity(Vertex.Carrier(U,s0),Vertex.Carrier(U,t0),
      Vertex.Box<H>,Vertex.Box<I>,Arrow.wrap_span(Vertex.Carrier(U,s0),Vertex.Carrier(U,t0),H,q),Arrow.wrap_key(H,I,k),rng) ->
    Multiplicity.TargetMultiplicity(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
      Vertex.Box<H>,Vertex.Box<I>,
      cast_span(U,Arrow.Code{s0,t0,H,I,q,k},s_v,t_v,src_eq,tgt_eq),Arrow.wrap_key(H,I,k),rng):
  match q:
    case Raw.Code{Fn.Code{fs},Fn.Code{ft}}:
      %hs@src_eq :
        Multiplicity.TargetMultiplicity(Vertex.Carrier(U,s0),Vertex.Carrier(U,t0),
          Vertex.Box<H>,Vertex.Box<I>,Arrow.wrap_span(Vertex.Carrier(U,s0),Vertex.Carrier(U,t0),H,Raw.Code{Fn.Code{fs},Fn.Code{ft}}),Arrow.wrap_key(H,I,k),rng) ->
        Multiplicity.TargetMultiplicity(Vertex.Carrier(U,_),Vertex.Carrier(U,t_v),
          Vertex.Box<H>,Vertex.Box<I>,
          cast_span(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k},_,t_v,hs,tgt_eq),Arrow.wrap_key(H,I,k),rng)
      %ht@tgt_eq :
        Multiplicity.TargetMultiplicity(Vertex.Carrier(U,s0),Vertex.Carrier(U,t0),
          Vertex.Box<H>,Vertex.Box<I>,Arrow.wrap_span(Vertex.Carrier(U,s0),Vertex.Carrier(U,t0),H,Raw.Code{Fn.Code{fs},Fn.Code{ft}}),Arrow.wrap_key(H,I,k),rng) ->
        Multiplicity.TargetMultiplicity(Vertex.Carrier(U,s0),Vertex.Carrier(U,_),
          Vertex.Box<H>,Vertex.Box<I>,
          cast_span(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k},s0,_,{==},ht),Arrow.wrap_key(H,I,k),rng)
      mult => mult

def cast_span_mult(-U: Data, +arrow: Arrow.Code<U>, +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>,
    +src_eq: {Arrow.source(U,arrow) == s_v : Vertex.Code<U>},
    +tgt_eq: {Arrow.target(U,arrow) == t_v : Vertex.Code<U>},
    +rng: Builtin.Range,
    mult: Bridge.ArrowTargetMult(U,rng,arrow)) ->
    Multiplicity.TargetMultiplicity(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
      Arrow.Head(U,arrow),Arrow.Identity(U,arrow),
      cast_span(U,arrow,s_v,t_v,src_eq,tgt_eq),Arrow.key(U,arrow),rng):
  match arrow:
    case Arrow.Code{s0,t0,H,I,q,k}:
      cast_span_mult_transport_gen(U,s0,t0,H,I,q,k,s_v,t_v,src_eq,tgt_eq,rng)(mult)

def cast_span_incl_transport_gen(-U: Data, +s0: Vertex.Code<U>, +t0: Vertex.Code<U>,
    -H: Data, -I: Data,
    +q: Raw.Code<Vertex.Carrier(U,s0),Vertex.Carrier(U,t0),H>, +k: Fn.Code<H,I>,
    +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>,
    +src_eq: {s0 == s_v : Vertex.Code<U>}, +tgt_eq: {t0 == t_v : Vertex.Code<U>}) ->
    LawInclusion.Inclusion(U,Vertex.Carrier(U,s0),Vertex.Carrier(U,t0),
      Vertex.Box<H>,Vertex.Box<I>,
      Arrow.wrap_span(Vertex.Carrier(U,s0),Vertex.Carrier(U,t0),H,q),Arrow.wrap_key(H,I,k),
      Vertex.embedding(U,s0),Vertex.embedding(U,t0)) ->
    LawInclusion.Inclusion(U,Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
      Vertex.Box<H>,Vertex.Box<I>,
      cast_span(U,Arrow.Code{s0,t0,H,I,q,k},s_v,t_v,src_eq,tgt_eq),Arrow.wrap_key(H,I,k),
      Vertex.embedding(U,s_v),Vertex.embedding(U,t_v)):
  match q:
    case Raw.Code{Fn.Code{fs},Fn.Code{ft}}:
      %hs@src_eq :
        LawInclusion.Inclusion(U,Vertex.Carrier(U,s0),Vertex.Carrier(U,t0),
          Vertex.Box<H>,Vertex.Box<I>,
          Arrow.wrap_span(Vertex.Carrier(U,s0),Vertex.Carrier(U,t0),H,Raw.Code{Fn.Code{fs},Fn.Code{ft}}),Arrow.wrap_key(H,I,k),
          Vertex.embedding(U,s0),Vertex.embedding(U,t0)) ->
        LawInclusion.Inclusion(U,Vertex.Carrier(U,_),Vertex.Carrier(U,t_v),
          Vertex.Box<H>,Vertex.Box<I>,
          cast_span(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k},_,t_v,hs,tgt_eq),Arrow.wrap_key(H,I,k),
          Vertex.embedding(U,_),Vertex.embedding(U,t_v))
      %ht@tgt_eq :
        LawInclusion.Inclusion(U,Vertex.Carrier(U,s0),Vertex.Carrier(U,t0),
          Vertex.Box<H>,Vertex.Box<I>,
          Arrow.wrap_span(Vertex.Carrier(U,s0),Vertex.Carrier(U,t0),H,Raw.Code{Fn.Code{fs},Fn.Code{ft}}),Arrow.wrap_key(H,I,k),
          Vertex.embedding(U,s0),Vertex.embedding(U,t0)) ->
        LawInclusion.Inclusion(U,Vertex.Carrier(U,s0),Vertex.Carrier(U,_),
          Vertex.Box<H>,Vertex.Box<I>,
          cast_span(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k},s0,_,{==},ht),Arrow.wrap_key(H,I,k),
          Vertex.embedding(U,s0),Vertex.embedding(U,_))
      inc => inc

def cast_span_inclusion(-U: Data, +arrow: Arrow.Code<U>, +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>,
    +src_eq: {Arrow.source(U,arrow) == s_v : Vertex.Code<U>},
    +tgt_eq: {Arrow.target(U,arrow) == t_v : Vertex.Code<U>},
    inc: Bridge.ArrowInclusion(U,arrow)) ->
    LawInclusion.Inclusion(U,Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
      Arrow.Head(U,arrow),Arrow.Identity(U,arrow),
      cast_span(U,arrow,s_v,t_v,src_eq,tgt_eq),Arrow.key(U,arrow),
      Vertex.embedding(U,s_v),Vertex.embedding(U,t_v)):
  match arrow:
    case Arrow.Code{s0,t0,H,I,q,k}:
      cast_span_incl_transport_gen(U,s0,t0,H,I,q,k,s_v,t_v,src_eq,tgt_eq)(inc)

# Aligned arrow isomorphism across two equal arrows and parallel endpoint casts.
def same_arrow_align_ends_step(-U: Data, +s0: Vertex.Code<U>, +t0: Vertex.Code<U>,
    +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>, -H: Data,
    -fs: H -> Vertex.Carrier(U,s0), -ft: H -> Vertex.Carrier(U,t0),
    +se1: {s0 == s_v : Vertex.Code<U>}, +te1: {t0 == t_v : Vertex.Code<U>},
    +se2: {s0 == s_v : Vertex.Code<U>}, +te2: {t0 == t_v : Vertex.Code<U>},
    inj_s: Ambient.Injective(Vertex.Carrier(U,s_v),U,Vertex.embedding(U,s_v)),
    inj_t: Ambient.Injective(Vertex.Carrier(U,t_v),U,Vertex.embedding(U,t_v)),
    +bx: Vertex.Box<H>,
    rs: &a0: Vertex.Carrier(U,s0) -> {a0 == fs(Vertex.unbox(H,bx)) : Vertex.Carrier(U,s0)},
    rt: &b0: Vertex.Carrier(U,t0) -> {b0 == ft(Vertex.unbox(H,bx)) : Vertex.Carrier(U,t0)}) ->
    Ends.Ends<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),Vertex.Box<H>,Vertex.Box<H>,
      Raw.Code{Fn.Code{x => KeyCast.cast(U,s0,s_v,se1,fs(Vertex.unbox(H,x)))},
               Fn.Code{x => KeyCast.cast(U,t0,t_v,te1,ft(Vertex.unbox(H,x)))}},
      Raw.Code{Fn.Code{x => KeyCast.cast(U,s0,s_v,se2,fs(Vertex.unbox(H,x)))},
               Fn.Code{x => KeyCast.cast(U,t0,t_v,te2,ft(Vertex.unbox(H,x)))}},
      bx,bx>:
  match rs:
    case (+a0,ha0_in):
      match rt:
        case (+b0,hb0_in):
          +ha0: {a0 == fs(Vertex.unbox(H,bx)) : Vertex.Carrier(U,s0)} = ha0_in
          +hb0: {b0 == ft(Vertex.unbox(H,bx)) : Vertex.Carrier(U,t0)} = hb0_in
          Ends.Ends{
            Equal.trans(Vertex.Carrier(U,s_v),
              KeyCast.cast(U,s0,s_v,se1,fs(Vertex.unbox(H,bx))),
              KeyCast.cast(U,s0,s_v,se1,a0),
              KeyCast.cast(U,s0,s_v,se2,fs(Vertex.unbox(H,bx))),
              Equal.sym(Vertex.Carrier(U,s_v),KeyCast.cast(U,s0,s_v,se1,a0),KeyCast.cast(U,s0,s_v,se1,fs(Vertex.unbox(H,bx))),
                Equal.cong(Vertex.Carrier(U,s0),Vertex.Carrier(U,s_v),z => KeyCast.cast(U,s0,s_v,se1,z),a0,fs(Vertex.unbox(H,bx)),ha0)),
              Equal.trans(Vertex.Carrier(U,s_v),
                KeyCast.cast(U,s0,s_v,se1,a0),
                KeyCast.cast(U,s0,s_v,se2,a0),
                KeyCast.cast(U,s0,s_v,se2,fs(Vertex.unbox(H,bx))),
                KeyCast.align(U,s0,s_v,se1,se2,a0,inj_s),
                Equal.cong(Vertex.Carrier(U,s0),Vertex.Carrier(U,s_v),z => KeyCast.cast(U,s0,s_v,se2,z),a0,fs(Vertex.unbox(H,bx)),ha0))),
            Equal.trans(Vertex.Carrier(U,t_v),
              KeyCast.cast(U,t0,t_v,te1,ft(Vertex.unbox(H,bx))),
              KeyCast.cast(U,t0,t_v,te1,b0),
              KeyCast.cast(U,t0,t_v,te2,ft(Vertex.unbox(H,bx))),
              Equal.sym(Vertex.Carrier(U,t_v),KeyCast.cast(U,t0,t_v,te1,b0),KeyCast.cast(U,t0,t_v,te1,ft(Vertex.unbox(H,bx))),
                Equal.cong(Vertex.Carrier(U,t0),Vertex.Carrier(U,t_v),z => KeyCast.cast(U,t0,t_v,te1,z),b0,ft(Vertex.unbox(H,bx)),hb0)),
              Equal.trans(Vertex.Carrier(U,t_v),
                KeyCast.cast(U,t0,t_v,te1,b0),
                KeyCast.cast(U,t0,t_v,te2,b0),
                KeyCast.cast(U,t0,t_v,te2,ft(Vertex.unbox(H,bx))),
                KeyCast.align(U,t0,t_v,te1,te2,b0,inj_t),
                Equal.cong(Vertex.Carrier(U,t0),Vertex.Carrier(U,t_v),z => KeyCast.cast(U,t0,t_v,te2,z),b0,ft(Vertex.unbox(H,bx)),hb0)))
          }

def same_arrow_align_out(-A: Data, -B: Data, -H: Data, -I: Data,
    -q1: Raw.Code<A,B,H>, -q2: Raw.Code<A,B,H>, +key: Fn.Code<H,I>,
    -x: H, -x2: H, -y: H, -y2: H, same: Key.Same(H,I,key,x,x2),
    first: Iso.Rel<A,B,H,H,q1,q2,Iso.identity_code(H,I,key),x,y>,
    second: Iso.Rel<A,B,H,H,q1,q2,Iso.identity_code(H,I,key),x2,y2>) -> Key.Same(H,I,key,y,y2):
  match first second:
    case Iso.Rel{Iso.Witness{xy},ends1} Iso.Rel{Iso.Witness{x2y2},ends2}:
      Key.same_trans(H,I,key,y,x,y2,Key.same_sym(H,I,key,x,y,xy),Key.same_trans(H,I,key,x,x2,y2,same,x2y2))

def same_arrow_align_in(-A: Data, -B: Data, -H: Data, -I: Data,
    -q1: Raw.Code<A,B,H>, -q2: Raw.Code<A,B,H>, +key: Fn.Code<H,I>,
    -x: H, -x2: H, -y: H, -y2: H, same: Key.Same(H,I,key,y,y2),
    first: Iso.Rel<A,B,H,H,q1,q2,Iso.identity_code(H,I,key),x,y>,
    second: Iso.Rel<A,B,H,H,q1,q2,Iso.identity_code(H,I,key),x2,y2>) -> Key.Same(H,I,key,x,x2):
  match first second:
    case Iso.Rel{Iso.Witness{xy},ends1} Iso.Rel{Iso.Witness{x2y2},ends2}:
      Key.same_trans(H,I,key,x,y,x2,xy,Key.same_trans(H,I,key,y,y2,x2,same,Key.same_sym(H,I,key,x2,y2,x2y2)))

def same_arrow_align_iso(-U: Data, +arr: Arrow.Code<U>, +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>,
    +se1: {Arrow.source(U,arr) == s_v : Vertex.Code<U>}, +te1: {Arrow.target(U,arr) == t_v : Vertex.Code<U>},
    +se2: {Arrow.source(U,arr) == s_v : Vertex.Code<U>}, +te2: {Arrow.target(U,arr) == t_v : Vertex.Code<U>},
    avalid1: Arrow.Valid(U,arr), avalid2: Arrow.Valid(U,arr),
    avalid3: Arrow.Valid(U,arr), avalid4: Arrow.Valid(U,arr),
    vs1: Vertex.Valid(U,s_v), vs2: Vertex.Valid(U,s_v),
    vs3: Vertex.Valid(U,s_v), vs4: Vertex.Valid(U,s_v),
    vt1: Vertex.Valid(U,t_v), vt2: Vertex.Valid(U,t_v),
    vt3: Vertex.Valid(U,t_v), vt4: Vertex.Valid(U,t_v)) ->
    Iso.Iso<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
      Arrow.Head(U,arr),Arrow.Head(U,arr),
      Arrow.Identity(U,arr),Arrow.Identity(U,arr),
      cast_span(U,arr,s_v,t_v,se1,te1),
      cast_span(U,arr,s_v,t_v,se2,te2),
      Arrow.key(U,arr),Arrow.key(U,arr)>:
  match arr:
    case Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k}:
      match avalid1:
        case ((uv1,wv1),((sl1,tl1),(kl1,rp1))):
          match avalid2:
            case ((uv2,wv2),((sl2,tl2),(kl2,rp2))):
              match avalid3:
                case ((uv3,wv3),((sl3,tl3),(kl3,rp3))):
                  match avalid4:
                    case ((uv4,wv4),((sl4,tl4),(kl4,rp4))):
                      +q1: Raw.Code<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),Vertex.Box<H>> =
                        Raw.Code{Fn.Code{x => KeyCast.cast(U,s0,s_v,se1,fs(Vertex.unbox(H,x)))},
                                 Fn.Code{x => KeyCast.cast(U,t0,t_v,te1,ft(Vertex.unbox(H,x)))}}
                      +q2: Raw.Code<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),Vertex.Box<H>> =
                        Raw.Code{Fn.Code{x => KeyCast.cast(U,s0,s_v,se2,fs(Vertex.unbox(H,x)))},
                                 Fn.Code{x => KeyCast.cast(U,t0,t_v,te2,ft(Vertex.unbox(H,x)))}}
                      +wk: Fn.Code<Vertex.Box<H>,Vertex.Box<I>> = Arrow.wrap_key(H,I,k)
                      +rc: Iso.Code<Vertex.Box<H>,Vertex.Box<H>> = Iso.identity_code(Vertex.Box<H>,Vertex.Box<I>,wk)
                      Iso.Iso{
                        rc,
                        x => x2 =>
                          (x,(x2,
                            (Iso.Rel{Iso.Witness{Key.same_refl(Vertex.Box<H>,Vertex.Box<I>,wk,x)},
                               same_arrow_align_ends_step(U,s0,t0,s_v,t_v,H,fs,ft,se1,te1,se2,te2,
                                 Interpret.vertex_inj(U,s_v,vs1),Interpret.vertex_inj(U,t_v,vt1),x,sl1(x),tl1(x))},
                             Iso.Rel{Iso.Witness{Key.same_refl(Vertex.Box<H>,Vertex.Box<I>,wk,x2)},
                               same_arrow_align_ends_step(U,s0,t0,s_v,t_v,H,fs,ft,se1,te1,se2,te2,
                                 Interpret.vertex_inj(U,s_v,vs2),Interpret.vertex_inj(U,t_v,vt2),x2,sl2(x2),tl2(x2))}))),
                        y => y2 =>
                          (y,(y2,
                            (Iso.Rel{Iso.Witness{Key.same_refl(Vertex.Box<H>,Vertex.Box<I>,wk,y)},
                               same_arrow_align_ends_step(U,s0,t0,s_v,t_v,H,fs,ft,se1,te1,se2,te2,
                                 Interpret.vertex_inj(U,s_v,vs3),Interpret.vertex_inj(U,t_v,vt3),y,sl3(y),tl3(y))},
                             Iso.Rel{Iso.Witness{Key.same_refl(Vertex.Box<H>,Vertex.Box<I>,wk,y2)},
                               same_arrow_align_ends_step(U,s0,t0,s_v,t_v,H,fs,ft,se1,te1,se2,te2,
                                 Interpret.vertex_inj(U,s_v,vs4),Interpret.vertex_inj(U,t_v,vt4),y2,sl4(y2),tl4(y2))}))),
                        x => x2 => y => y2 => same => first => second =>
                          same_arrow_align_out(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),Vertex.Box<H>,Vertex.Box<I>,
                            q1,q2,wk,x,x2,y,y2,same,first,second),
                        x => x2 => y => y2 => same => first => second =>
                          same_arrow_align_in(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),Vertex.Box<H>,Vertex.Box<I>,
                            q1,q2,wk,x,x2,y,y2,same,first,second)
                      }

def aligned_arrow_iso_gen(-U: Data, +arr1: Arrow.Code<U>, +arr2: Arrow.Code<U>,
    +ea: {arr1 == arr2 : Arrow.Code<U>},
    +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>) ->
    @+se1: {Arrow.source(U,arr1) == s_v : Vertex.Code<U>} ->
    @+te1: {Arrow.target(U,arr1) == t_v : Vertex.Code<U>} ->
    @+se2: {Arrow.source(U,arr2) == s_v : Vertex.Code<U>} ->
    @+te2: {Arrow.target(U,arr2) == t_v : Vertex.Code<U>} ->
    Arrow.Valid(U,arr2) -> Arrow.Valid(U,arr2) -> Arrow.Valid(U,arr2) -> Arrow.Valid(U,arr2) ->
    Vertex.Valid(U,s_v) -> Vertex.Valid(U,s_v) -> Vertex.Valid(U,s_v) -> Vertex.Valid(U,s_v) ->
    Vertex.Valid(U,t_v) -> Vertex.Valid(U,t_v) -> Vertex.Valid(U,t_v) -> Vertex.Valid(U,t_v) ->
    Iso.Iso<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
      Arrow.Head(U,arr1),Arrow.Head(U,arr2),
      Arrow.Identity(U,arr1),Arrow.Identity(U,arr2),
      cast_span(U,arr1,s_v,t_v,se1,te1),
      cast_span(U,arr2,s_v,t_v,se2,te2),
      Arrow.key(U,arr1),Arrow.key(U,arr2)>:
  %h@ea :
    @+se1: {Arrow.source(U,arr1) == s_v : Vertex.Code<U>} ->
    @+te1: {Arrow.target(U,arr1) == t_v : Vertex.Code<U>} ->
    @+se2: {Arrow.source(U,_) == s_v : Vertex.Code<U>} ->
    @+te2: {Arrow.target(U,_) == t_v : Vertex.Code<U>} ->
    Arrow.Valid(U,_) -> Arrow.Valid(U,_) -> Arrow.Valid(U,_) -> Arrow.Valid(U,_) ->
    Vertex.Valid(U,s_v) -> Vertex.Valid(U,s_v) -> Vertex.Valid(U,s_v) -> Vertex.Valid(U,s_v) ->
    Vertex.Valid(U,t_v) -> Vertex.Valid(U,t_v) -> Vertex.Valid(U,t_v) -> Vertex.Valid(U,t_v) ->
    Iso.Iso<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
      Arrow.Head(U,arr1),Arrow.Head(U,_),
      Arrow.Identity(U,arr1),Arrow.Identity(U,_),
      cast_span(U,arr1,s_v,t_v,se1,te1),
      cast_span(U,_,s_v,t_v,se2,te2),
      Arrow.key(U,arr1),Arrow.key(U,_)>
  se1 => te1 => se2 => te2 => av1 => av2 => av3 => av4 => vs1 => vs2 => vs3 => vs4 => vt1 => vt2 => vt3 => vt4 =>
    same_arrow_align_iso(U,arr1,s_v,t_v,se1,te1,se2,te2,av1,av2,av3,av4,vs1,vs2,vs3,vs4,vt1,vt2,vt3,vt4)

def aligned_arrow_iso(-U: Data, +arr1: Arrow.Code<U>, +arr2: Arrow.Code<U>,
    +ea: {arr1 == arr2 : Arrow.Code<U>},
    +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>,
    +se1: {Arrow.source(U,arr1) == s_v : Vertex.Code<U>}, +te1: {Arrow.target(U,arr1) == t_v : Vertex.Code<U>},
    +se2: {Arrow.source(U,arr2) == s_v : Vertex.Code<U>}, +te2: {Arrow.target(U,arr2) == t_v : Vertex.Code<U>},
    av1: Arrow.Valid(U,arr2), av2: Arrow.Valid(U,arr2), av3: Arrow.Valid(U,arr2), av4: Arrow.Valid(U,arr2),
    vs1: Vertex.Valid(U,s_v), vs2: Vertex.Valid(U,s_v), vs3: Vertex.Valid(U,s_v), vs4: Vertex.Valid(U,s_v),
    vt1: Vertex.Valid(U,t_v), vt2: Vertex.Valid(U,t_v), vt3: Vertex.Valid(U,t_v), vt4: Vertex.Valid(U,t_v)) ->
    Iso.Iso<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
      Arrow.Head(U,arr1),Arrow.Head(U,arr2),
      Arrow.Identity(U,arr1),Arrow.Identity(U,arr2),
      cast_span(U,arr1,s_v,t_v,se1,te1),
      cast_span(U,arr2,s_v,t_v,se2,te2),
      Arrow.key(U,arr1),Arrow.key(U,arr2)>:
  aligned_arrow_iso_gen(U,arr1,arr2,ea,s_v,t_v)(se1,te1,se2,te2,av1,av2,av3,av4,vs1,vs2,vs3,vs4,vt1,vt2,vt3,vt4)

# ============================================================================
# Section 2: Reflecting Inverse & Commutation onto Aligned Arrows
# ============================================================================
# Finite-arity Data tabulations of Graph.Same on Opposite/Bool (2 vertices, 2 edges)
# and Triangle/TriangleEdge (3 vertices, 3 edges). In Bend 2, a single affine
# Fn.Same callback can only inspect one edge; tabulating the 2 or 3 finite arity
# components as Data is propositionally identical to Graph.Same in Lean and
# converts both to and from Graph.Same.

def OppositeSameData(-U: Data,
    f: Graph.Code<Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>>,
    g: Graph.Code<Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>>) -> Data:
  match f g:
    case Graph.Code{Fn.Code{fv},Fn.Code{fe}} Graph.Code{Fn.Code{gv},Fn.Code{ge}}:
      Pair.LinkPair<
        Pair.LinkPair<{fv(Arity.Left{}) == gv(Arity.Left{}) : Vertex.Code<U>},
                      {fv(Arity.Right{}) == gv(Arity.Right{}) : Vertex.Code<U>}>,
        Pair.LinkPair<{fe(False{}) == ge(False{}) : Arrow.Code<U>},
                      {fe(True{}) == ge(True{}) : Arrow.Code<U>}>>

def opposite_same_v_dispatch(-U: Data,
    -fv: Arity.Opposite -> Vertex.Code<U>, -gv: Arity.Opposite -> Vertex.Code<U>,
    +el: {fv(Arity.Left{}) == gv(Arity.Left{}) : Vertex.Code<U>},
    +er: {fv(Arity.Right{}) == gv(Arity.Right{}) : Vertex.Code<U>},
    +v: Arity.Opposite) -> {fv(v) == gv(v) : Vertex.Code<U>}:
  match v:
    case Arity.Left{}: el
    case Arity.Right{}: er

def opposite_same_e_dispatch(-U: Data,
    -fe: Bool -> Arrow.Code<U>, -ge: Bool -> Arrow.Code<U>,
    +ef: {fe(False{}) == ge(False{}) : Arrow.Code<U>},
    +et: {fe(True{}) == ge(True{}) : Arrow.Code<U>},
    +b: Bool) -> {fe(b) == ge(b) : Arrow.Code<U>}:
  match b:
    case False{}: ef
    case True{}: et

def opposite_same_to_graph_same(-U: Data,
    +f: Graph.Code<Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>>,
    +g: Graph.Code<Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>>,
    +same: OppositeSameData(U,f,g)) ->
    Graph.Same(Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>,f,g):
  match f g:
    case Graph.Code{Fn.Code{fv},Fn.Code{fe}} Graph.Code{Fn.Code{gv},Fn.Code{ge}}:
      match same:
        case Pair.LinkPair{Pair.LinkPair{el,er},Pair.LinkPair{ef,et}}:
          (v => opposite_same_v_dispatch(U,fv,gv,el,er,v),
           b => opposite_same_e_dispatch(U,fe,ge,ef,et,b))

def opposite_same_of_graph_same2(-U: Data,
    +f: Graph.Code<Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>>,
    +g: Graph.Code<Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>>,
    s1: Graph.Same(Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>,f,g),
    s2: Graph.Same(Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>,f,g)) ->
    OppositeSameData(U,f,g):
  match f g:
    case Graph.Code{Fn.Code{fv},Fn.Code{fe}} Graph.Code{Fn.Code{gv},Fn.Code{ge}}:
      match s1:
        case (sv1,se1):
          match s2:
            case (sv2,se2):
              Pair.LinkPair{
                Pair.LinkPair{sv1(Arity.Left{}),sv2(Arity.Right{})},
                Pair.LinkPair{se1(False{}),se2(True{})}
              }

def opposite_same_refl(-U: Data,
    +f: Graph.Code<Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>>) ->
    OppositeSameData(U,f,f):
  match f:
    case Graph.Code{Fn.Code{fv},Fn.Code{fe}}:
      Pair.LinkPair{Pair.LinkPair{{==},{==}},Pair.LinkPair{{==},{==}}}

def opposite_same_trans(-U: Data,
    +f: Graph.Code<Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>>,
    +g: Graph.Code<Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>>,
    +h: Graph.Code<Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>>,
    +fg: OppositeSameData(U,f,g),
    +gh: OppositeSameData(U,g,h)) ->
    OppositeSameData(U,f,h):
  match f g h:
    case Graph.Code{Fn.Code{fv},Fn.Code{fe}} Graph.Code{Fn.Code{gv},Fn.Code{ge}} Graph.Code{Fn.Code{hv},Fn.Code{he}}:
      match fg:
        case Pair.LinkPair{Pair.LinkPair{vl1,vr1},Pair.LinkPair{ef1,et1}}:
          match gh:
            case Pair.LinkPair{Pair.LinkPair{vl2,vr2},Pair.LinkPair{ef2,et2}}:
              Pair.LinkPair{
                Pair.LinkPair{
                  Equal.trans(Vertex.Code<U>,fv(Arity.Left{}),gv(Arity.Left{}),hv(Arity.Left{}),vl1,vl2),
                  Equal.trans(Vertex.Code<U>,fv(Arity.Right{}),gv(Arity.Right{}),hv(Arity.Right{}),vr1,vr2)},
                Pair.LinkPair{
                  Equal.trans(Arrow.Code<U>,fe(False{}),ge(False{}),he(False{}),ef1,ef2),
                  Equal.trans(Arrow.Code<U>,fe(True{}),ge(True{}),he(True{}),et1,et2)}
              }

def opposite_packet_same_data(-U: Data, +packet: Packet.Opposite<U>,
    +diagram: Graph.Code<Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>>,
    +same: {Packet.opposite_code(U,packet) == diagram : Graph.Code<Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>>}) ->
    OppositeSameData(U,Packet.opposite_code(U,packet),diagram):
  %same : OppositeSameData(U,Packet.opposite_code(U,packet),_)
  opposite_same_refl(U,Packet.opposite_code(U,packet))

type InverseWitness<-U: Data,
    -binding: Graph.Code<Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>>> is Type:
  InverseWitness{
    +diagram: Graph.Code<Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>>,
    primitive: Concrete.Primitive<U,Builtin.Inverse{},diagram>,
    +equal: OppositeSameData(U,diagram,binding)
  }

def introduce_inverse_witness(-U: Data, +packet: Packet.Opposite<U>,
    +binding: Graph.Code<Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>>,
    admission: Binding.Valid(U,Arity.Opposite,Bool,Arity.opposite(),Packet.opposite_code(U,packet)),
    proof: Dispatch.Meaning(U,Builtin.Inverse{},packet),
    +equal: OppositeSameData(U,Packet.opposite_code(U,packet),binding)) ->
    InverseWitness<U,binding>:
  InverseWitness{
    Packet.opposite_code(U,packet),
    Concrete.Primitive{packet,{==},admission,proof},
    equal
  }

def inverse_witness_to_meaning(-U: Data,
    +binding: Graph.Code<Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>>,
    w: InverseWitness<U,binding>) ->
    Concrete.Meaning(U,Builtin.Inverse{},binding):
  match w:
    case InverseWitness{diagram,Concrete.Primitive{packet,same,adm,proof},equal}:
      Concrete.respects(U)(Builtin.Inverse{},Packet.opposite_code(U,packet),binding,
        opposite_same_to_graph_same(U,Packet.opposite_code(U,packet),binding,
          opposite_same_trans(U,Packet.opposite_code(U,packet),diagram,binding,
            opposite_packet_same_data(U,packet,diagram,same),equal)),
        Concrete.introduce(U,Builtin.Inverse{},packet,adm,proof))

def opposite_edge_false_eq_gen(-U: Data,
    +f: Graph.Code<Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>>,
    +g: Graph.Code<Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>>,
    +src: Arrow.Code<U>, +dst: Arrow.Code<U>,
    sel_f: Fn.At(Bool,Arrow.Code<U>,Graph.edge_code(Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>,f),False{},src),
    sel_g: Fn.At(Bool,Arrow.Code<U>,Graph.edge_code(Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>,g),False{},dst),
    +same: OppositeSameData(U,f,g)) ->
    {src == dst : Arrow.Code<U>}:
  match f g:
    case Graph.Code{Fn.Code{fv},Fn.Code{fe}} Graph.Code{Fn.Code{gv},Fn.Code{ge}}:
      match same:
        case Pair.LinkPair{vs,Pair.LinkPair{ef,et}}:
          Equal.trans(Arrow.Code<U>,src,fe(False{}),dst,sel_f,
            Equal.trans(Arrow.Code<U>,fe(False{}),ge(False{}),dst,ef,Equal.sym(Arrow.Code<U>,dst,ge(False{}),sel_g)))

def opposite_edge_false_eq(-U: Data, +packet: Packet.Opposite<U>,
    +binding: Graph.Code<Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>>,
    +target: Arrow.Code<U>,
    selected: Fn.At(Bool,Arrow.Code<U>,Graph.edge_code(Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>,binding),False{},target),
    +same: OppositeSameData(U,Packet.opposite_code(U,packet),binding)) ->
    {Packet.opposite_edge(U,packet,False{}) == target : Arrow.Code<U>}:
  opposite_edge_false_eq_gen(U,Packet.opposite_code(U,packet),binding,Packet.opposite_edge(U,packet,False{}),target,{==},selected,same)

def opposite_edge_true_eq_gen(-U: Data,
    +f: Graph.Code<Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>>,
    +g: Graph.Code<Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>>,
    +src: Arrow.Code<U>, +dst: Arrow.Code<U>,
    sel_f: Fn.At(Bool,Arrow.Code<U>,Graph.edge_code(Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>,f),True{},src),
    sel_g: Fn.At(Bool,Arrow.Code<U>,Graph.edge_code(Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>,g),True{},dst),
    +same: OppositeSameData(U,f,g)) ->
    {src == dst : Arrow.Code<U>}:
  match f g:
    case Graph.Code{Fn.Code{fv},Fn.Code{fe}} Graph.Code{Fn.Code{gv},Fn.Code{ge}}:
      match same:
        case Pair.LinkPair{vs,Pair.LinkPair{ef,et}}:
          Equal.trans(Arrow.Code<U>,src,fe(True{}),dst,sel_f,
            Equal.trans(Arrow.Code<U>,fe(True{}),ge(True{}),dst,et,Equal.sym(Arrow.Code<U>,dst,ge(True{}),sel_g)))

def opposite_edge_true_eq(-U: Data, +packet: Packet.Opposite<U>,
    +binding: Graph.Code<Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>>,
    +target: Arrow.Code<U>,
    selected: Fn.At(Bool,Arrow.Code<U>,Graph.edge_code(Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>,binding),True{},target),
    +same: OppositeSameData(U,Packet.opposite_code(U,packet),binding)) ->
    {Packet.opposite_edge(U,packet,True{}) == target : Arrow.Code<U>}:
  opposite_edge_true_eq_gen(U,Packet.opposite_code(U,packet),binding,Packet.opposite_edge(U,packet,True{}),target,{==},selected,same)

def opposite_vertex_left_eq_gen(-U: Data,
    +f: Graph.Code<Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>>,
    +g: Graph.Code<Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>>,
    +src: Vertex.Code<U>, +dst: Vertex.Code<U>,
    sel_f: Fn.At(Arity.Opposite,Vertex.Code<U>,Graph.vertex_code(Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>,f),Arity.Left{},src),
    sel_g: Fn.At(Arity.Opposite,Vertex.Code<U>,Graph.vertex_code(Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>,g),Arity.Left{},dst),
    +same: OppositeSameData(U,f,g)) ->
    {src == dst : Vertex.Code<U>}:
  match f g:
    case Graph.Code{Fn.Code{fv},Fn.Code{fe}} Graph.Code{Fn.Code{gv},Fn.Code{ge}}:
      match same:
        case Pair.LinkPair{Pair.LinkPair{vl,vr},es}:
          Equal.trans(Vertex.Code<U>,src,fv(Arity.Left{}),dst,sel_f,
            Equal.trans(Vertex.Code<U>,fv(Arity.Left{}),gv(Arity.Left{}),dst,vl,Equal.sym(Vertex.Code<U>,dst,gv(Arity.Left{}),sel_g)))

def opposite_vertex_left_eq(-U: Data, +packet: Packet.Opposite<U>,
    +binding: Graph.Code<Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>>,
    +target: Vertex.Code<U>,
    selected: Fn.At(Arity.Opposite,Vertex.Code<U>,Graph.vertex_code(Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>,binding),Arity.Left{},target),
    +same: OppositeSameData(U,Packet.opposite_code(U,packet),binding)) ->
    {Packet.opposite_vertex(U,packet,Arity.Left{}) == target : Vertex.Code<U>}:
  opposite_vertex_left_eq_gen(U,Packet.opposite_code(U,packet),binding,Packet.opposite_vertex(U,packet,Arity.Left{}),target,{==},selected,same)

def opposite_vertex_right_eq_gen(-U: Data,
    +f: Graph.Code<Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>>,
    +g: Graph.Code<Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>>,
    +src: Vertex.Code<U>, +dst: Vertex.Code<U>,
    sel_f: Fn.At(Arity.Opposite,Vertex.Code<U>,Graph.vertex_code(Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>,f),Arity.Right{},src),
    sel_g: Fn.At(Arity.Opposite,Vertex.Code<U>,Graph.vertex_code(Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>,g),Arity.Right{},dst),
    +same: OppositeSameData(U,f,g)) ->
    {src == dst : Vertex.Code<U>}:
  match f g:
    case Graph.Code{Fn.Code{fv},Fn.Code{fe}} Graph.Code{Fn.Code{gv},Fn.Code{ge}}:
      match same:
        case Pair.LinkPair{Pair.LinkPair{vl,vr},es}:
          Equal.trans(Vertex.Code<U>,src,fv(Arity.Right{}),dst,sel_f,
            Equal.trans(Vertex.Code<U>,fv(Arity.Right{}),gv(Arity.Right{}),dst,vr,Equal.sym(Vertex.Code<U>,dst,gv(Arity.Right{}),sel_g)))

def opposite_vertex_right_eq(-U: Data, +packet: Packet.Opposite<U>,
    +binding: Graph.Code<Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>>,
    +target: Vertex.Code<U>,
    selected: Fn.At(Arity.Opposite,Vertex.Code<U>,Graph.vertex_code(Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>,binding),Arity.Right{},target),
    +same: OppositeSameData(U,Packet.opposite_code(U,packet),binding)) ->
    {Packet.opposite_vertex(U,packet,Arity.Right{}) == target : Vertex.Code<U>}:
  opposite_vertex_right_eq_gen(U,Packet.opposite_code(U,packet),binding,Packet.opposite_vertex(U,packet,Arity.Right{}),target,{==},selected,same)

def cast_inverse_endpoints(-U: Data, +ps: Vertex.Code<U>, +pt: Vertex.Code<U>,
    -H: Data, -I: Data, -K: Data, -J: Data,
    +q: Raw.Code<Vertex.Carrier(U,ps),Vertex.Carrier(U,pt),H>, +qi: Fn.Code<H,I>,
    +r: Raw.Code<Vertex.Carrier(U,pt),Vertex.Carrier(U,ps),K>, +ri: Fn.Code<K,J>,
    +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>,
    +eps: {ps == s_v : Vertex.Code<U>}, +ept: {pt == t_v : Vertex.Code<U>}) ->
    Path.Inverse(Vertex.Carrier(U,ps),Vertex.Carrier(U,pt),
      Vertex.Box<H>,Vertex.Box<K>,Vertex.Box<I>,Vertex.Box<J>,
      Arrow.wrap_span(Vertex.Carrier(U,ps),Vertex.Carrier(U,pt),H,q),
      Arrow.wrap_span(Vertex.Carrier(U,pt),Vertex.Carrier(U,ps),K,r),
      Arrow.wrap_key(H,I,qi),Arrow.wrap_key(K,J,ri)) ->
    Path.Inverse(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
      Vertex.Box<H>,Vertex.Box<K>,Vertex.Box<I>,Vertex.Box<J>,
      cast_span(U,Arrow.Code{ps,pt,H,I,q,qi},s_v,t_v,eps,ept),
      cast_span(U,Arrow.Code{pt,ps,K,J,r,ri},t_v,s_v,ept,eps),
      Arrow.wrap_key(H,I,qi),Arrow.wrap_key(K,J,ri)):
  match q:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}}:
      match r:
        case Raw.Code{Fn.Code{rs},Fn.Code{rt}}:
          %hs@eps :
            Path.Inverse(Vertex.Carrier(U,ps),Vertex.Carrier(U,pt),
              Vertex.Box<H>,Vertex.Box<K>,Vertex.Box<I>,Vertex.Box<J>,
              Arrow.wrap_span(Vertex.Carrier(U,ps),Vertex.Carrier(U,pt),H,Raw.Code{Fn.Code{qs},Fn.Code{qt}}),
              Arrow.wrap_span(Vertex.Carrier(U,pt),Vertex.Carrier(U,ps),K,Raw.Code{Fn.Code{rs},Fn.Code{rt}}),
              Arrow.wrap_key(H,I,qi),Arrow.wrap_key(K,J,ri)) ->
            Path.Inverse(Vertex.Carrier(U,_),Vertex.Carrier(U,t_v),
              Vertex.Box<H>,Vertex.Box<K>,Vertex.Box<I>,Vertex.Box<J>,
              cast_span(U,Arrow.Code{ps,pt,H,I,Raw.Code{Fn.Code{qs},Fn.Code{qt}},qi},_,t_v,hs,ept),
              cast_span(U,Arrow.Code{pt,ps,K,J,Raw.Code{Fn.Code{rs},Fn.Code{rt}},ri},t_v,_,ept,hs),
              Arrow.wrap_key(H,I,qi),Arrow.wrap_key(K,J,ri))
          %ht@ept :
            Path.Inverse(Vertex.Carrier(U,ps),Vertex.Carrier(U,pt),
              Vertex.Box<H>,Vertex.Box<K>,Vertex.Box<I>,Vertex.Box<J>,
              Arrow.wrap_span(Vertex.Carrier(U,ps),Vertex.Carrier(U,pt),H,Raw.Code{Fn.Code{qs},Fn.Code{qt}}),
              Arrow.wrap_span(Vertex.Carrier(U,pt),Vertex.Carrier(U,ps),K,Raw.Code{Fn.Code{rs},Fn.Code{rt}}),
              Arrow.wrap_key(H,I,qi),Arrow.wrap_key(K,J,ri)) ->
            Path.Inverse(Vertex.Carrier(U,ps),Vertex.Carrier(U,_),
              Vertex.Box<H>,Vertex.Box<K>,Vertex.Box<I>,Vertex.Box<J>,
              cast_span(U,Arrow.Code{ps,pt,H,I,Raw.Code{Fn.Code{qs},Fn.Code{qt}},qi},ps,_,{==},ht),
              cast_span(U,Arrow.Code{pt,ps,K,J,Raw.Code{Fn.Code{rs},Fn.Code{rt}},ri},_,ps,ht,{==}),
              Arrow.wrap_key(H,I,qi),Arrow.wrap_key(K,J,ri))
          inv => inv

def reflect_inverse(-U: Data,
    +binding: Graph.Code<Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>>,
    +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>,
    +arr_fwd: Arrow.Code<U>, +arr_opp: Arrow.Code<U>,
    sel_vs: Fn.At(Arity.Opposite,Vertex.Code<U>,Graph.vertex_code(Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>,binding),Arity.Left{},s_v),
    sel_vt: Fn.At(Arity.Opposite,Vertex.Code<U>,Graph.vertex_code(Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>,binding),Arity.Right{},t_v),
    sel_ef: Fn.At(Bool,Arrow.Code<U>,Graph.edge_code(Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>,binding),False{},arr_fwd),
    sel_eo: Fn.At(Bool,Arrow.Code<U>,Graph.edge_code(Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>,binding),True{},arr_opp),
    +se_f: {Arrow.source(U,arr_fwd) == s_v : Vertex.Code<U>},
    +te_f: {Arrow.target(U,arr_fwd) == t_v : Vertex.Code<U>},
    +se_o: {Arrow.source(U,arr_opp) == t_v : Vertex.Code<U>},
    +te_o: {Arrow.target(U,arr_opp) == s_v : Vertex.Code<U>},
    av_f: Structural.Copies(4n,Arrow.Valid(U,arr_fwd)),
    av_o: Structural.Copies(4n,Arrow.Valid(U,arr_opp)),
    vvs: Structural.Copies(8n,Vertex.Valid(U,s_v)),
    vvt: Structural.Copies(8n,Vertex.Valid(U,t_v)),
    w: InverseWitness<U,binding>) ->
    Path.Inverse(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
      Arrow.Head(U,arr_fwd),Arrow.Head(U,arr_opp),
      Arrow.Identity(U,arr_fwd),Arrow.Identity(U,arr_opp),
      cast_span(U,arr_fwd,s_v,t_v,se_f,te_f),
      cast_span(U,arr_opp,t_v,s_v,se_o,te_o),
      Arrow.key(U,arr_fwd),Arrow.key(U,arr_opp)):
  match av_f:
    case (af1,(af2,(af3,(af4,afr)))):
      match av_o:
        case (ao1,(ao2,(ao3,(ao4,aor)))):
          match vvs:
            case (vs1,(vs2,(vs3,(vs4,(vs5,(vs6,(vs7,(vs8,vsr)))))))):
              match vvt:
                case (vt1,(vt2,(vt3,(vt4,(vt5,(vt6,(vt7,(vt8,vtr)))))))):
                  match w:
                    case InverseWitness{diagram,Concrete.Primitive{Packet.Opposite{ps,pt,Packet.Edge{H,I,q,qi},Packet.Edge{K,J,r,ri}},same,adm,proof},equal}:
                      +pkt: Packet.Opposite<U> = Packet.Opposite{ps,pt,Packet.Edge{H,I,q,qi},Packet.Edge{K,J,r,ri}}
                      +gst: OppositeSameData(U,Packet.opposite_code(U,pkt),binding) =
                        opposite_same_trans(U,Packet.opposite_code(U,pkt),diagram,binding,
                          opposite_packet_same_data(U,pkt,diagram,same),equal)
                      +eps: {ps == s_v : Vertex.Code<U>} =
                        opposite_vertex_left_eq(U,pkt,binding,s_v,sel_vs,gst)
                      +ept: {pt == t_v : Vertex.Code<U>} =
                        opposite_vertex_right_eq(U,pkt,binding,t_v,sel_vt,gst)
                      +ef: {Arrow.Code{ps,pt,H,I,q,qi} == arr_fwd : Arrow.Code<U>} =
                        opposite_edge_false_eq(U,pkt,binding,arr_fwd,sel_ef,gst)
                      +eo: {Arrow.Code{pt,ps,K,J,r,ri} == arr_opp : Arrow.Code<U>} =
                        opposite_edge_true_eq(U,pkt,binding,arr_opp,sel_eo,gst)
                      Path.inverse_forward(
                        Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
                        Vertex.Box<H>,Vertex.Box<K>,Arrow.Head(U,arr_fwd),Arrow.Head(U,arr_opp),
                        Vertex.Box<I>,Vertex.Box<J>,Arrow.Identity(U,arr_fwd),Arrow.Identity(U,arr_opp),
                        cast_span(U,Arrow.Code{ps,pt,H,I,q,qi},s_v,t_v,eps,ept),
                        cast_span(U,Arrow.Code{pt,ps,K,J,r,ri},t_v,s_v,ept,eps),
                        cast_span(U,arr_fwd,s_v,t_v,se_f,te_f),
                        cast_span(U,arr_opp,t_v,s_v,se_o,te_o),
                        Arrow.wrap_key(H,I,qi),Arrow.wrap_key(K,J,ri),
                        Arrow.key(U,arr_fwd),Arrow.key(U,arr_opp),
                        aligned_arrow_iso(U,Arrow.Code{ps,pt,H,I,q,qi},arr_fwd,ef,s_v,t_v,eps,ept,se_f,te_f,
                          af1,af2,af3,af4,vs1,vs2,vs3,vs4,vt1,vt2,vt3,vt4),
                        aligned_arrow_iso(U,Arrow.Code{pt,ps,K,J,r,ri},arr_opp,eo,t_v,s_v,ept,eps,se_o,te_o,
                          ao1,ao2,ao3,ao4,vt5,vt6,vt7,vt8,vs5,vs6,vs7,vs8),
                        cast_inverse_endpoints(U,ps,pt,H,I,K,J,q,qi,r,ri,s_v,t_v,eps,ept)(proof))

def TriangleSameData(-U: Data,
    f: Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>,
    g: Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>) -> Data:
  match f g:
    case Graph.Code{Fn.Code{fv},Fn.Code{fe}} Graph.Code{Fn.Code{gv},Fn.Code{ge}}:
      Pair.LinkPair<
        Pair.LinkPair<{fv(Arity.First{}) == gv(Arity.First{}) : Vertex.Code<U>},
          Pair.LinkPair<{fv(Arity.Middle{}) == gv(Arity.Middle{}) : Vertex.Code<U>},
                        {fv(Arity.Last{}) == gv(Arity.Last{}) : Vertex.Code<U>}>>,
        Pair.LinkPair<{fe(Arity.FirstArrow{}) == ge(Arity.FirstArrow{}) : Arrow.Code<U>},
          Pair.LinkPair<{fe(Arity.SecondArrow{}) == ge(Arity.SecondArrow{}) : Arrow.Code<U>},
                        {fe(Arity.DirectArrow{}) == ge(Arity.DirectArrow{}) : Arrow.Code<U>}>>>

def triangle_same_v_dispatch(-U: Data,
    -fv: Arity.Triangle -> Vertex.Code<U>, -gv: Arity.Triangle -> Vertex.Code<U>,
    +e1: {fv(Arity.First{}) == gv(Arity.First{}) : Vertex.Code<U>},
    +e2: {fv(Arity.Middle{}) == gv(Arity.Middle{}) : Vertex.Code<U>},
    +e3: {fv(Arity.Last{}) == gv(Arity.Last{}) : Vertex.Code<U>},
    +v: Arity.Triangle) -> {fv(v) == gv(v) : Vertex.Code<U>}:
  match v:
    case Arity.First{}: e1
    case Arity.Middle{}: e2
    case Arity.Last{}: e3

def triangle_same_e_dispatch(-U: Data,
    -fe: Arity.TriangleEdge -> Arrow.Code<U>, -ge: Arity.TriangleEdge -> Arrow.Code<U>,
    +e1: {fe(Arity.FirstArrow{}) == ge(Arity.FirstArrow{}) : Arrow.Code<U>},
    +e2: {fe(Arity.SecondArrow{}) == ge(Arity.SecondArrow{}) : Arrow.Code<U>},
    +e3: {fe(Arity.DirectArrow{}) == ge(Arity.DirectArrow{}) : Arrow.Code<U>},
    +e: Arity.TriangleEdge) -> {fe(e) == ge(e) : Arrow.Code<U>}:
  match e:
    case Arity.FirstArrow{}: e1
    case Arity.SecondArrow{}: e2
    case Arity.DirectArrow{}: e3

def triangle_same_to_graph_same(-U: Data,
    +f: Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>,
    +g: Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>,
    +same: TriangleSameData(U,f,g)) ->
    Graph.Same(Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>,f,g):
  match f g:
    case Graph.Code{Fn.Code{fv},Fn.Code{fe}} Graph.Code{Fn.Code{gv},Fn.Code{ge}}:
      match same:
        case Pair.LinkPair{Pair.LinkPair{v1,Pair.LinkPair{v2,v3}},Pair.LinkPair{e1,Pair.LinkPair{e2,e3}}}:
          (v => triangle_same_v_dispatch(U,fv,gv,v1,v2,v3,v),
           e => triangle_same_e_dispatch(U,fe,ge,e1,e2,e3,e))

def triangle_same_of_graph_same3(-U: Data,
    +f: Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>,
    +g: Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>,
    s1: Graph.Same(Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>,f,g),
    s2: Graph.Same(Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>,f,g),
    s3: Graph.Same(Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>,f,g)) ->
    TriangleSameData(U,f,g):
  match f g:
    case Graph.Code{Fn.Code{fv},Fn.Code{fe}} Graph.Code{Fn.Code{gv},Fn.Code{ge}}:
      match s1:
        case (sv1,se1):
          match s2:
            case (sv2,se2):
              match s3:
                case (sv3,se3):
                  Pair.LinkPair{
                    Pair.LinkPair{sv1(Arity.First{}),Pair.LinkPair{sv2(Arity.Middle{}),sv3(Arity.Last{})}},
                    Pair.LinkPair{se1(Arity.FirstArrow{}),Pair.LinkPair{se2(Arity.SecondArrow{}),se3(Arity.DirectArrow{})}}
                  }

def triangle_same_refl(-U: Data,
    +f: Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>) ->
    TriangleSameData(U,f,f):
  match f:
    case Graph.Code{Fn.Code{fv},Fn.Code{fe}}:
      Pair.LinkPair{
        Pair.LinkPair{{==},Pair.LinkPair{{==},{==}}},
        Pair.LinkPair{{==},Pair.LinkPair{{==},{==}}}
      }

def triangle_same_trans(-U: Data,
    +f: Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>,
    +g: Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>,
    +h: Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>,
    +fg: TriangleSameData(U,f,g),
    +gh: TriangleSameData(U,g,h)) ->
    TriangleSameData(U,f,h):
  match f g h:
    case Graph.Code{Fn.Code{fv},Fn.Code{fe}} Graph.Code{Fn.Code{gv},Fn.Code{ge}} Graph.Code{Fn.Code{hv},Fn.Code{he}}:
      match fg:
        case Pair.LinkPair{Pair.LinkPair{v11,Pair.LinkPair{v12,v13}},Pair.LinkPair{e11,Pair.LinkPair{e12,e13}}}:
          match gh:
            case Pair.LinkPair{Pair.LinkPair{v21,Pair.LinkPair{v22,v23}},Pair.LinkPair{e21,Pair.LinkPair{e22,e23}}}:
              Pair.LinkPair{
                Pair.LinkPair{
                  Equal.trans(Vertex.Code<U>,fv(Arity.First{}),gv(Arity.First{}),hv(Arity.First{}),v11,v21),
                  Pair.LinkPair{
                    Equal.trans(Vertex.Code<U>,fv(Arity.Middle{}),gv(Arity.Middle{}),hv(Arity.Middle{}),v12,v22),
                    Equal.trans(Vertex.Code<U>,fv(Arity.Last{}),gv(Arity.Last{}),hv(Arity.Last{}),v13,v23)}},
                Pair.LinkPair{
                  Equal.trans(Arrow.Code<U>,fe(Arity.FirstArrow{}),ge(Arity.FirstArrow{}),he(Arity.FirstArrow{}),e11,e21),
                  Pair.LinkPair{
                    Equal.trans(Arrow.Code<U>,fe(Arity.SecondArrow{}),ge(Arity.SecondArrow{}),he(Arity.SecondArrow{}),e12,e22),
                    Equal.trans(Arrow.Code<U>,fe(Arity.DirectArrow{}),ge(Arity.DirectArrow{}),he(Arity.DirectArrow{}),e13,e23)}}
              }

def triangle_packet_same_data(-U: Data, +packet: Packet.Triangle<U>,
    +diagram: Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>,
    +same: {Packet.triangle_code(U,packet) == diagram : Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>}) ->
    TriangleSameData(U,Packet.triangle_code(U,packet),diagram):
  %same : TriangleSameData(U,Packet.triangle_code(U,packet),_)
  triangle_same_refl(U,Packet.triangle_code(U,packet))

type CommutationWitness<-U: Data,
    -binding: Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>> is Type:
  CommutationWitness{
    +diagram: Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>,
    primitive: Concrete.Primitive<U,Builtin.Commutation{},diagram>,
    +equal: TriangleSameData(U,diagram,binding)
  }

def introduce_commutation_witness(-U: Data, +packet: Packet.Triangle<U>,
    +binding: Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>,
    admission: Binding.Valid(U,Arity.Triangle,Arity.TriangleEdge,Arity.triangle(),Packet.triangle_code(U,packet)),
    proof: Dispatch.Meaning(U,Builtin.Commutation{},packet),
    +equal: TriangleSameData(U,Packet.triangle_code(U,packet),binding)) ->
    CommutationWitness<U,binding>:
  CommutationWitness{
    Packet.triangle_code(U,packet),
    Concrete.Primitive{packet,{==},admission,proof},
    equal
  }

def commutation_witness_to_meaning(-U: Data,
    +binding: Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>,
    w: CommutationWitness<U,binding>) ->
    Concrete.Meaning(U,Builtin.Commutation{},binding):
  match w:
    case CommutationWitness{diagram,Concrete.Primitive{packet,same,adm,proof},equal}:
      Concrete.respects(U)(Builtin.Commutation{},Packet.triangle_code(U,packet),binding,
        triangle_same_to_graph_same(U,Packet.triangle_code(U,packet),binding,
          triangle_same_trans(U,Packet.triangle_code(U,packet),diagram,binding,
            triangle_packet_same_data(U,packet,diagram,same),equal)),
        Concrete.introduce(U,Builtin.Commutation{},packet,adm,proof))

def triangle_vertex_first_eq_gen(-U: Data,
    +f: Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>,
    +g: Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>,
    +src: Vertex.Code<U>, +dst: Vertex.Code<U>,
    sel_f: Fn.At(Arity.Triangle,Vertex.Code<U>,Graph.vertex_code(Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>,f),Arity.First{},src),
    sel_g: Fn.At(Arity.Triangle,Vertex.Code<U>,Graph.vertex_code(Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>,g),Arity.First{},dst),
    +same: TriangleSameData(U,f,g)) ->
    {src == dst : Vertex.Code<U>}:
  match f g:
    case Graph.Code{Fn.Code{fv},Fn.Code{fe}} Graph.Code{Fn.Code{gv},Fn.Code{ge}}:
      match same:
        case Pair.LinkPair{Pair.LinkPair{v1,Pair.LinkPair{v2,v3}},es}:
          Equal.trans(Vertex.Code<U>,src,fv(Arity.First{}),dst,sel_f,
            Equal.trans(Vertex.Code<U>,fv(Arity.First{}),gv(Arity.First{}),dst,v1,Equal.sym(Vertex.Code<U>,dst,gv(Arity.First{}),sel_g)))

def triangle_vertex_first_eq(-U: Data, +packet: Packet.Triangle<U>,
    +binding: Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>,
    +target: Vertex.Code<U>,
    selected: Fn.At(Arity.Triangle,Vertex.Code<U>,Graph.vertex_code(Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>,binding),Arity.First{},target),
    +same: TriangleSameData(U,Packet.triangle_code(U,packet),binding)) ->
    {Packet.triangle_vertex(U,packet,Arity.First{}) == target : Vertex.Code<U>}:
  triangle_vertex_first_eq_gen(U,Packet.triangle_code(U,packet),binding,Packet.triangle_vertex(U,packet,Arity.First{}),target,{==},selected,same)

def triangle_vertex_middle_eq_gen(-U: Data,
    +f: Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>,
    +g: Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>,
    +src: Vertex.Code<U>, +dst: Vertex.Code<U>,
    sel_f: Fn.At(Arity.Triangle,Vertex.Code<U>,Graph.vertex_code(Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>,f),Arity.Middle{},src),
    sel_g: Fn.At(Arity.Triangle,Vertex.Code<U>,Graph.vertex_code(Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>,g),Arity.Middle{},dst),
    +same: TriangleSameData(U,f,g)) ->
    {src == dst : Vertex.Code<U>}:
  match f g:
    case Graph.Code{Fn.Code{fv},Fn.Code{fe}} Graph.Code{Fn.Code{gv},Fn.Code{ge}}:
      match same:
        case Pair.LinkPair{Pair.LinkPair{v1,Pair.LinkPair{v2,v3}},es}:
          Equal.trans(Vertex.Code<U>,src,fv(Arity.Middle{}),dst,sel_f,
            Equal.trans(Vertex.Code<U>,fv(Arity.Middle{}),gv(Arity.Middle{}),dst,v2,Equal.sym(Vertex.Code<U>,dst,gv(Arity.Middle{}),sel_g)))

def triangle_vertex_middle_eq(-U: Data, +packet: Packet.Triangle<U>,
    +binding: Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>,
    +target: Vertex.Code<U>,
    selected: Fn.At(Arity.Triangle,Vertex.Code<U>,Graph.vertex_code(Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>,binding),Arity.Middle{},target),
    +same: TriangleSameData(U,Packet.triangle_code(U,packet),binding)) ->
    {Packet.triangle_vertex(U,packet,Arity.Middle{}) == target : Vertex.Code<U>}:
  triangle_vertex_middle_eq_gen(U,Packet.triangle_code(U,packet),binding,Packet.triangle_vertex(U,packet,Arity.Middle{}),target,{==},selected,same)

def triangle_vertex_last_eq_gen(-U: Data,
    +f: Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>,
    +g: Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>,
    +src: Vertex.Code<U>, +dst: Vertex.Code<U>,
    sel_f: Fn.At(Arity.Triangle,Vertex.Code<U>,Graph.vertex_code(Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>,f),Arity.Last{},src),
    sel_g: Fn.At(Arity.Triangle,Vertex.Code<U>,Graph.vertex_code(Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>,g),Arity.Last{},dst),
    +same: TriangleSameData(U,f,g)) ->
    {src == dst : Vertex.Code<U>}:
  match f g:
    case Graph.Code{Fn.Code{fv},Fn.Code{fe}} Graph.Code{Fn.Code{gv},Fn.Code{ge}}:
      match same:
        case Pair.LinkPair{Pair.LinkPair{v1,Pair.LinkPair{v2,v3}},es}:
          Equal.trans(Vertex.Code<U>,src,fv(Arity.Last{}),dst,sel_f,
            Equal.trans(Vertex.Code<U>,fv(Arity.Last{}),gv(Arity.Last{}),dst,v3,Equal.sym(Vertex.Code<U>,dst,gv(Arity.Last{}),sel_g)))

def triangle_vertex_last_eq(-U: Data, +packet: Packet.Triangle<U>,
    +binding: Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>,
    +target: Vertex.Code<U>,
    selected: Fn.At(Arity.Triangle,Vertex.Code<U>,Graph.vertex_code(Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>,binding),Arity.Last{},target),
    +same: TriangleSameData(U,Packet.triangle_code(U,packet),binding)) ->
    {Packet.triangle_vertex(U,packet,Arity.Last{}) == target : Vertex.Code<U>}:
  triangle_vertex_last_eq_gen(U,Packet.triangle_code(U,packet),binding,Packet.triangle_vertex(U,packet,Arity.Last{}),target,{==},selected,same)

def triangle_edge_first_eq_gen(-U: Data,
    +f: Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>,
    +g: Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>,
    +src: Arrow.Code<U>, +dst: Arrow.Code<U>,
    sel_f: Fn.At(Arity.TriangleEdge,Arrow.Code<U>,Graph.edge_code(Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>,f),Arity.FirstArrow{},src),
    sel_g: Fn.At(Arity.TriangleEdge,Arrow.Code<U>,Graph.edge_code(Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>,g),Arity.FirstArrow{},dst),
    +same: TriangleSameData(U,f,g)) ->
    {src == dst : Arrow.Code<U>}:
  match f g:
    case Graph.Code{Fn.Code{fv},Fn.Code{fe}} Graph.Code{Fn.Code{gv},Fn.Code{ge}}:
      match same:
        case Pair.LinkPair{vs,Pair.LinkPair{e1,Pair.LinkPair{e2,e3}}}:
          Equal.trans(Arrow.Code<U>,src,fe(Arity.FirstArrow{}),dst,sel_f,
            Equal.trans(Arrow.Code<U>,fe(Arity.FirstArrow{}),ge(Arity.FirstArrow{}),dst,e1,Equal.sym(Arrow.Code<U>,dst,ge(Arity.FirstArrow{}),sel_g)))

def triangle_edge_first_eq(-U: Data, +packet: Packet.Triangle<U>,
    +binding: Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>,
    +target: Arrow.Code<U>,
    selected: Fn.At(Arity.TriangleEdge,Arrow.Code<U>,Graph.edge_code(Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>,binding),Arity.FirstArrow{},target),
    +same: TriangleSameData(U,Packet.triangle_code(U,packet),binding)) ->
    {Packet.triangle_edge(U,packet,Arity.FirstArrow{}) == target : Arrow.Code<U>}:
  triangle_edge_first_eq_gen(U,Packet.triangle_code(U,packet),binding,Packet.triangle_edge(U,packet,Arity.FirstArrow{}),target,{==},selected,same)

def triangle_edge_second_eq_gen(-U: Data,
    +f: Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>,
    +g: Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>,
    +src: Arrow.Code<U>, +dst: Arrow.Code<U>,
    sel_f: Fn.At(Arity.TriangleEdge,Arrow.Code<U>,Graph.edge_code(Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>,f),Arity.SecondArrow{},src),
    sel_g: Fn.At(Arity.TriangleEdge,Arrow.Code<U>,Graph.edge_code(Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>,g),Arity.SecondArrow{},dst),
    +same: TriangleSameData(U,f,g)) ->
    {src == dst : Arrow.Code<U>}:
  match f g:
    case Graph.Code{Fn.Code{fv},Fn.Code{fe}} Graph.Code{Fn.Code{gv},Fn.Code{ge}}:
      match same:
        case Pair.LinkPair{vs,Pair.LinkPair{e1,Pair.LinkPair{e2,e3}}}:
          Equal.trans(Arrow.Code<U>,src,fe(Arity.SecondArrow{}),dst,sel_f,
            Equal.trans(Arrow.Code<U>,fe(Arity.SecondArrow{}),ge(Arity.SecondArrow{}),dst,e2,Equal.sym(Arrow.Code<U>,dst,ge(Arity.SecondArrow{}),sel_g)))

def triangle_edge_second_eq(-U: Data, +packet: Packet.Triangle<U>,
    +binding: Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>,
    +target: Arrow.Code<U>,
    selected: Fn.At(Arity.TriangleEdge,Arrow.Code<U>,Graph.edge_code(Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>,binding),Arity.SecondArrow{},target),
    +same: TriangleSameData(U,Packet.triangle_code(U,packet),binding)) ->
    {Packet.triangle_edge(U,packet,Arity.SecondArrow{}) == target : Arrow.Code<U>}:
  triangle_edge_second_eq_gen(U,Packet.triangle_code(U,packet),binding,Packet.triangle_edge(U,packet,Arity.SecondArrow{}),target,{==},selected,same)

def triangle_edge_direct_eq_gen(-U: Data,
    +f: Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>,
    +g: Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>,
    +src: Arrow.Code<U>, +dst: Arrow.Code<U>,
    sel_f: Fn.At(Arity.TriangleEdge,Arrow.Code<U>,Graph.edge_code(Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>,f),Arity.DirectArrow{},src),
    sel_g: Fn.At(Arity.TriangleEdge,Arrow.Code<U>,Graph.edge_code(Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>,g),Arity.DirectArrow{},dst),
    +same: TriangleSameData(U,f,g)) ->
    {src == dst : Arrow.Code<U>}:
  match f g:
    case Graph.Code{Fn.Code{fv},Fn.Code{fe}} Graph.Code{Fn.Code{gv},Fn.Code{ge}}:
      match same:
        case Pair.LinkPair{vs,Pair.LinkPair{e1,Pair.LinkPair{e2,e3}}}:
          Equal.trans(Arrow.Code<U>,src,fe(Arity.DirectArrow{}),dst,sel_f,
            Equal.trans(Arrow.Code<U>,fe(Arity.DirectArrow{}),ge(Arity.DirectArrow{}),dst,e3,Equal.sym(Arrow.Code<U>,dst,ge(Arity.DirectArrow{}),sel_g)))

def triangle_edge_direct_eq(-U: Data, +packet: Packet.Triangle<U>,
    +binding: Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>,
    +target: Arrow.Code<U>,
    selected: Fn.At(Arity.TriangleEdge,Arrow.Code<U>,Graph.edge_code(Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>,binding),Arity.DirectArrow{},target),
    +same: TriangleSameData(U,Packet.triangle_code(U,packet),binding)) ->
    {Packet.triangle_edge(U,packet,Arity.DirectArrow{}) == target : Arrow.Code<U>}:
  triangle_edge_direct_eq_gen(U,Packet.triangle_code(U,packet),binding,Packet.triangle_edge(U,packet,Arity.DirectArrow{}),target,{==},selected,same)

def cast_commutation_endpoints(-U: Data, +pa: Vertex.Code<U>, +pb: Vertex.Code<U>, +pc: Vertex.Code<U>,
    -H: Data, -I: Data, -K: Data, -J: Data, -M: Data, -N: Data,
    +q: Raw.Code<Vertex.Carrier(U,pa),Vertex.Carrier(U,pb),H>, +qi: Fn.Code<H,I>,
    +r: Raw.Code<Vertex.Carrier(U,pb),Vertex.Carrier(U,pc),K>, +ri: Fn.Code<K,J>,
    +s: Raw.Code<Vertex.Carrier(U,pa),Vertex.Carrier(U,pc),M>, +si: Fn.Code<M,N>,
    +va: Vertex.Code<U>, +vb: Vertex.Code<U>, +vc: Vertex.Code<U>,
    +epa: {pa == va : Vertex.Code<U>}, +epb: {pb == vb : Vertex.Code<U>}, +epc: {pc == vc : Vertex.Code<U>}) ->
    Path.Commutation(Vertex.Carrier(U,pa),Vertex.Carrier(U,pb),Vertex.Carrier(U,pc),
      Vertex.Box<H>,Vertex.Box<K>,Vertex.Box<M>,Vertex.Box<I>,Vertex.Box<J>,Vertex.Box<N>,
      Arrow.wrap_span(Vertex.Carrier(U,pa),Vertex.Carrier(U,pb),H,q),
      Arrow.wrap_span(Vertex.Carrier(U,pb),Vertex.Carrier(U,pc),K,r),
      Arrow.wrap_span(Vertex.Carrier(U,pa),Vertex.Carrier(U,pc),M,s),
      Arrow.wrap_key(H,I,qi),Arrow.wrap_key(K,J,ri),Arrow.wrap_key(M,N,si)) ->
    Path.Commutation(Vertex.Carrier(U,va),Vertex.Carrier(U,vb),Vertex.Carrier(U,vc),
      Vertex.Box<H>,Vertex.Box<K>,Vertex.Box<M>,Vertex.Box<I>,Vertex.Box<J>,Vertex.Box<N>,
      cast_span(U,Arrow.Code{pa,pb,H,I,q,qi},va,vb,epa,epb),
      cast_span(U,Arrow.Code{pb,pc,K,J,r,ri},vb,vc,epb,epc),
      cast_span(U,Arrow.Code{pa,pc,M,N,s,si},va,vc,epa,epc),
      Arrow.wrap_key(H,I,qi),Arrow.wrap_key(K,J,ri),Arrow.wrap_key(M,N,si)):
  match q:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}}:
      match r:
        case Raw.Code{Fn.Code{rs},Fn.Code{rt}}:
          match s:
            case Raw.Code{Fn.Code{ss},Fn.Code{st}}:
              %ha@epa :
                Path.Commutation(Vertex.Carrier(U,pa),Vertex.Carrier(U,pb),Vertex.Carrier(U,pc),
                  Vertex.Box<H>,Vertex.Box<K>,Vertex.Box<M>,Vertex.Box<I>,Vertex.Box<J>,Vertex.Box<N>,
                  Arrow.wrap_span(Vertex.Carrier(U,pa),Vertex.Carrier(U,pb),H,Raw.Code{Fn.Code{qs},Fn.Code{qt}}),
                  Arrow.wrap_span(Vertex.Carrier(U,pb),Vertex.Carrier(U,pc),K,Raw.Code{Fn.Code{rs},Fn.Code{rt}}),
                  Arrow.wrap_span(Vertex.Carrier(U,pa),Vertex.Carrier(U,pc),M,Raw.Code{Fn.Code{ss},Fn.Code{st}}),
                  Arrow.wrap_key(H,I,qi),Arrow.wrap_key(K,J,ri),Arrow.wrap_key(M,N,si)) ->
                Path.Commutation(Vertex.Carrier(U,_),Vertex.Carrier(U,vb),Vertex.Carrier(U,vc),
                  Vertex.Box<H>,Vertex.Box<K>,Vertex.Box<M>,Vertex.Box<I>,Vertex.Box<J>,Vertex.Box<N>,
                  cast_span(U,Arrow.Code{pa,pb,H,I,Raw.Code{Fn.Code{qs},Fn.Code{qt}},qi},_,vb,ha,epb),
                  cast_span(U,Arrow.Code{pb,pc,K,J,Raw.Code{Fn.Code{rs},Fn.Code{rt}},ri},vb,vc,epb,epc),
                  cast_span(U,Arrow.Code{pa,pc,M,N,Raw.Code{Fn.Code{ss},Fn.Code{st}},si},_,vc,ha,epc),
                  Arrow.wrap_key(H,I,qi),Arrow.wrap_key(K,J,ri),Arrow.wrap_key(M,N,si))
              %hb@epb :
                Path.Commutation(Vertex.Carrier(U,pa),Vertex.Carrier(U,pb),Vertex.Carrier(U,pc),
                  Vertex.Box<H>,Vertex.Box<K>,Vertex.Box<M>,Vertex.Box<I>,Vertex.Box<J>,Vertex.Box<N>,
                  Arrow.wrap_span(Vertex.Carrier(U,pa),Vertex.Carrier(U,pb),H,Raw.Code{Fn.Code{qs},Fn.Code{qt}}),
                  Arrow.wrap_span(Vertex.Carrier(U,pb),Vertex.Carrier(U,pc),K,Raw.Code{Fn.Code{rs},Fn.Code{rt}}),
                  Arrow.wrap_span(Vertex.Carrier(U,pa),Vertex.Carrier(U,pc),M,Raw.Code{Fn.Code{ss},Fn.Code{st}}),
                  Arrow.wrap_key(H,I,qi),Arrow.wrap_key(K,J,ri),Arrow.wrap_key(M,N,si)) ->
                Path.Commutation(Vertex.Carrier(U,pa),Vertex.Carrier(U,_),Vertex.Carrier(U,vc),
                  Vertex.Box<H>,Vertex.Box<K>,Vertex.Box<M>,Vertex.Box<I>,Vertex.Box<J>,Vertex.Box<N>,
                  cast_span(U,Arrow.Code{pa,pb,H,I,Raw.Code{Fn.Code{qs},Fn.Code{qt}},qi},pa,_,{==},hb),
                  cast_span(U,Arrow.Code{pb,pc,K,J,Raw.Code{Fn.Code{rs},Fn.Code{rt}},ri},_,vc,hb,epc),
                  cast_span(U,Arrow.Code{pa,pc,M,N,Raw.Code{Fn.Code{ss},Fn.Code{st}},si},pa,vc,{==},epc),
                  Arrow.wrap_key(H,I,qi),Arrow.wrap_key(K,J,ri),Arrow.wrap_key(M,N,si))
              %hc@epc :
                Path.Commutation(Vertex.Carrier(U,pa),Vertex.Carrier(U,pb),Vertex.Carrier(U,pc),
                  Vertex.Box<H>,Vertex.Box<K>,Vertex.Box<M>,Vertex.Box<I>,Vertex.Box<J>,Vertex.Box<N>,
                  Arrow.wrap_span(Vertex.Carrier(U,pa),Vertex.Carrier(U,pb),H,Raw.Code{Fn.Code{qs},Fn.Code{qt}}),
                  Arrow.wrap_span(Vertex.Carrier(U,pb),Vertex.Carrier(U,pc),K,Raw.Code{Fn.Code{rs},Fn.Code{rt}}),
                  Arrow.wrap_span(Vertex.Carrier(U,pa),Vertex.Carrier(U,pc),M,Raw.Code{Fn.Code{ss},Fn.Code{st}}),
                  Arrow.wrap_key(H,I,qi),Arrow.wrap_key(K,J,ri),Arrow.wrap_key(M,N,si)) ->
                Path.Commutation(Vertex.Carrier(U,pa),Vertex.Carrier(U,pb),Vertex.Carrier(U,_),
                  Vertex.Box<H>,Vertex.Box<K>,Vertex.Box<M>,Vertex.Box<I>,Vertex.Box<J>,Vertex.Box<N>,
                  cast_span(U,Arrow.Code{pa,pb,H,I,Raw.Code{Fn.Code{qs},Fn.Code{qt}},qi},pa,pb,{==},{==}),
                  cast_span(U,Arrow.Code{pb,pc,K,J,Raw.Code{Fn.Code{rs},Fn.Code{rt}},ri},pb,_,{==},hc),
                  cast_span(U,Arrow.Code{pa,pc,M,N,Raw.Code{Fn.Code{ss},Fn.Code{st}},si},pa,_,{==},hc),
                  Arrow.wrap_key(H,I,qi),Arrow.wrap_key(K,J,ri),Arrow.wrap_key(M,N,si))
              comm => comm

def reflect_commutation(-U: Data,
    +binding: Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>,
    +va: Vertex.Code<U>, +vb: Vertex.Code<U>, +vc: Vertex.Code<U>,
    +arr1: Arrow.Code<U>, +arr2: Arrow.Code<U>, +arr3: Arrow.Code<U>,
    sel_va: Fn.At(Arity.Triangle,Vertex.Code<U>,Graph.vertex_code(Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>,binding),Arity.First{},va),
    sel_vb: Fn.At(Arity.Triangle,Vertex.Code<U>,Graph.vertex_code(Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>,binding),Arity.Middle{},vb),
    sel_vc: Fn.At(Arity.Triangle,Vertex.Code<U>,Graph.vertex_code(Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>,binding),Arity.Last{},vc),
    sel_e1: Fn.At(Arity.TriangleEdge,Arrow.Code<U>,Graph.edge_code(Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>,binding),Arity.FirstArrow{},arr1),
    sel_e2: Fn.At(Arity.TriangleEdge,Arrow.Code<U>,Graph.edge_code(Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>,binding),Arity.SecondArrow{},arr2),
    sel_e3: Fn.At(Arity.TriangleEdge,Arrow.Code<U>,Graph.edge_code(Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>,binding),Arity.DirectArrow{},arr3),
    +se1: {Arrow.source(U,arr1) == va : Vertex.Code<U>}, +te1: {Arrow.target(U,arr1) == vb : Vertex.Code<U>},
    +se2: {Arrow.source(U,arr2) == vb : Vertex.Code<U>}, +te2: {Arrow.target(U,arr2) == vc : Vertex.Code<U>},
    +se3: {Arrow.source(U,arr3) == va : Vertex.Code<U>}, +te3: {Arrow.target(U,arr3) == vc : Vertex.Code<U>},
    av1: Structural.Copies(4n,Arrow.Valid(U,arr1)),
    av2: Structural.Copies(4n,Arrow.Valid(U,arr2)),
    av3: Structural.Copies(4n,Arrow.Valid(U,arr3)),
    vva: Structural.Copies(8n,Vertex.Valid(U,va)),
    vvb: Structural.Copies(8n,Vertex.Valid(U,vb)),
    vvc: Structural.Copies(8n,Vertex.Valid(U,vc)),
    w: CommutationWitness<U,binding>) ->
    Path.Commutation(Vertex.Carrier(U,va),Vertex.Carrier(U,vb),Vertex.Carrier(U,vc),
      Arrow.Head(U,arr1),Arrow.Head(U,arr2),Arrow.Head(U,arr3),
      Arrow.Identity(U,arr1),Arrow.Identity(U,arr2),Arrow.Identity(U,arr3),
      cast_span(U,arr1,va,vb,se1,te1),
      cast_span(U,arr2,vb,vc,se2,te2),
      cast_span(U,arr3,va,vc,se3,te3),
      Arrow.key(U,arr1),Arrow.key(U,arr2),Arrow.key(U,arr3)):
  match av1:
    case (a11,(a12,(a13,(a14,a1r)))):
      match av2:
        case (a21,(a22,(a23,(a24,a2r)))):
          match av3:
            case (a31,(a32,(a33,(a34,a3r)))):
              match vva:
                case (va1,(va2,(va3,(va4,(va5,(va6,(va7,(va8,var)))))))):
                  match vvb:
                    case (vb1,(vb2,(vb3,(vb4,(vb5,(vb6,(vb7,(vb8,vbr)))))))):
                      match vvc:
                        case (vc1,(vc2,(vc3,(vc4,(vc5,(vc6,(vc7,(vc8,vcr)))))))):
                          match w:
                            case CommutationWitness{diagram,Concrete.Primitive{Packet.Triangle{pa,pb,pc,Packet.Edge{H,I,q,qi},Packet.Edge{K,J,r,ri},Packet.Edge{M,N,s,si}},same,adm,proof},equal}:
                              +pkt: Packet.Triangle<U> = Packet.Triangle{pa,pb,pc,Packet.Edge{H,I,q,qi},Packet.Edge{K,J,r,ri},Packet.Edge{M,N,s,si}}
                              +gst: TriangleSameData(U,Packet.triangle_code(U,pkt),binding) =
                                triangle_same_trans(U,Packet.triangle_code(U,pkt),diagram,binding,
                                  triangle_packet_same_data(U,pkt,diagram,same),equal)
                              +epa: {pa == va : Vertex.Code<U>} =
                                triangle_vertex_first_eq(U,pkt,binding,va,sel_va,gst)
                              +epb: {pb == vb : Vertex.Code<U>} =
                                triangle_vertex_middle_eq(U,pkt,binding,vb,sel_vb,gst)
                              +epc: {pc == vc : Vertex.Code<U>} =
                                triangle_vertex_last_eq(U,pkt,binding,vc,sel_vc,gst)
                              +ee1: {Arrow.Code{pa,pb,H,I,q,qi} == arr1 : Arrow.Code<U>} =
                                triangle_edge_first_eq(U,pkt,binding,arr1,sel_e1,gst)
                              +ee2: {Arrow.Code{pb,pc,K,J,r,ri} == arr2 : Arrow.Code<U>} =
                                triangle_edge_second_eq(U,pkt,binding,arr2,sel_e2,gst)
                              +ee3: {Arrow.Code{pa,pc,M,N,s,si} == arr3 : Arrow.Code<U>} =
                                triangle_edge_direct_eq(U,pkt,binding,arr3,sel_e3,gst)
                              Path.commutation_forward(
                                Vertex.Carrier(U,va),Vertex.Carrier(U,vb),Vertex.Carrier(U,vc),
                                Vertex.Box<H>,Vertex.Box<K>,Vertex.Box<M>,
                                Arrow.Head(U,arr1),Arrow.Head(U,arr2),Arrow.Head(U,arr3),
                                Vertex.Box<I>,Vertex.Box<J>,Vertex.Box<N>,
                                Arrow.Identity(U,arr1),Arrow.Identity(U,arr2),Arrow.Identity(U,arr3),
                                cast_span(U,Arrow.Code{pa,pb,H,I,q,qi},va,vb,epa,epb),
                                cast_span(U,Arrow.Code{pb,pc,K,J,r,ri},vb,vc,epb,epc),
                                cast_span(U,Arrow.Code{pa,pc,M,N,s,si},va,vc,epa,epc),
                                cast_span(U,arr1,va,vb,se1,te1),
                                cast_span(U,arr2,vb,vc,se2,te2),
                                cast_span(U,arr3,va,vc,se3,te3),
                                Arrow.wrap_key(H,I,qi),Arrow.wrap_key(K,J,ri),Arrow.wrap_key(M,N,si),
                                Arrow.key(U,arr1),Arrow.key(U,arr2),Arrow.key(U,arr3),
                                aligned_arrow_iso(U,Arrow.Code{pa,pb,H,I,q,qi},arr1,ee1,va,vb,epa,epb,se1,te1,
                                  a11,a12,a13,a14,va1,va2,va3,va4,vb1,vb2,vb3,vb4),
                                aligned_arrow_iso(U,Arrow.Code{pb,pc,K,J,r,ri},arr2,ee2,vb,vc,epb,epc,se2,te2,
                                  a21,a22,a23,a24,vb5,vb6,vb7,vb8,vc1,vc2,vc3,vc4),
                                aligned_arrow_iso(U,Arrow.Code{pa,pc,M,N,s,si},arr3,ee3,va,vc,epa,epc,se3,te3,
                                  a31,a32,a33,a34,va5,va6,va7,va8,vc5,vc6,vc7,vc8),
                                cast_commutation_endpoints(U,pa,pb,pc,H,I,K,J,M,N,q,qi,r,ri,s,si,va,vb,vc,epa,epb,epc)(proof))

# ============================================================================
# Section 3: Ambient Pair Vertex & Relational Span Isomorphism
# ============================================================================

def ArrowSourceAt(-U: Data, arrow: Arrow.Code<U>, -link: Arrow.Head(U,arrow), -left: Vertex.Carrier(U,Arrow.source(U,arrow))) -> Data:
  match arrow:
    case Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k}:
      {left == fs(Vertex.unbox(H,link)) : Vertex.Carrier(U,s0)}

def ArrowTargetAt(-U: Data, arrow: Arrow.Code<U>, -link: Arrow.Head(U,arrow), -right: Vertex.Carrier(U,Arrow.target(U,arrow))) -> Data:
  match arrow:
    case Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k}:
      {right == ft(Vertex.unbox(H,link)) : Vertex.Carrier(U,t0)}

type AmbientLink<-U: Data, -arrow: Arrow.Code<U>> is Data:
  AmbientLink{
    +link: Arrow.Head(U,arrow),
    +left: Vertex.Carrier(U,Arrow.source(U,arrow)),
    +right: Vertex.Carrier(U,Arrow.target(U,arrow)),
    +left_u: U,
    +right_u: U,
    +src_eq: ArrowSourceAt(U,arrow,link,left),
    +tgt_eq: ArrowTargetAt(U,arrow,link,right),
    +left_owned: Interpret.CarrierOwned(U,Arrow.source(U,arrow),left,left_u),
    +right_owned: Interpret.CarrierOwned(U,Arrow.target(U,arrow),right,right_u)
  }

def ambient_pair(-U: Data, -arrow: Arrow.Code<U>, al: AmbientLink<U,arrow>) -> Pair.LinkPair<U,U>:
  match al:
    case AmbientLink{lk,l,r,lu,ru,se,te,lo,ro}:
      Pair.LinkPair{lu,ru}

def ambient_vertex(-U: Data, +arrow: Arrow.Code<U>) -> Vertex.Code<Pair.LinkPair<U,U>>:
  Vertex.Code{AmbientLink<U,arrow>,Fn.Code{ambient_pair(U,arrow)}}

def al_link(-U: Data, -arrow: Arrow.Code<U>, al: AmbientLink<U,arrow>) -> Arrow.Head(U,arrow):
  match al:
    case AmbientLink{lk,l0,r0,lu0,ru0,se0,te0,lo0,ro0}: lk

def al_left(-U: Data, -arrow: Arrow.Code<U>, al: AmbientLink<U,arrow>) -> Vertex.Carrier(U,Arrow.source(U,arrow)):
  match al:
    case AmbientLink{lk,l0,r0,lu0,ru0,se0,te0,lo0,ro0}: l0

def al_right(-U: Data, -arrow: Arrow.Code<U>, al: AmbientLink<U,arrow>) -> Vertex.Carrier(U,Arrow.target(U,arrow)):
  match al:
    case AmbientLink{lk,l0,r0,lu0,ru0,se0,te0,lo0,ro0}: r0

def al_src_eq(-U: Data, -arrow: Arrow.Code<U>, +al: AmbientLink<U,arrow>) ->
    ArrowSourceAt(U,arrow,al_link(U,arrow,al),al_left(U,arrow,al)):
  match al:
    case AmbientLink{lk,l0,r0,lu0,ru0,se0,te0,lo0,ro0}: se0

def al_tgt_eq(-U: Data, -arrow: Arrow.Code<U>, +al: AmbientLink<U,arrow>) ->
    ArrowTargetAt(U,arrow,al_link(U,arrow,al),al_right(U,arrow,al)):
  match al:
    case AmbientLink{lk,l0,r0,lu0,ru0,se0,te0,lo0,ro0}: te0

def rlink_au(-U: Data, -src: Vertex.Code<U>, -dst: Vertex.Code<U>,
    -rel: Vertex.Code<Pair.LinkPair<U,U>>, l: Interpret.RestrictedLink<U,src,dst,rel>) -> U:
  match l:
    case Interpret.RestrictedLink{a,b,au,bu,oa,ob,ir}: au

def rlink_bu(-U: Data, -src: Vertex.Code<U>, -dst: Vertex.Code<U>,
    -rel: Vertex.Code<Pair.LinkPair<U,U>>, l: Interpret.RestrictedLink<U,src,dst,rel>) -> U:
  match l:
    case Interpret.RestrictedLink{a,b,au,bu,oa,ob,ir}: bu

def rlink_oa(-U: Data, -src: Vertex.Code<U>, -dst: Vertex.Code<U>,
    -rel: Vertex.Code<Pair.LinkPair<U,U>>, +l: Interpret.RestrictedLink<U,src,dst,rel>) ->
    Interpret.CarrierOwned(U,src,Interpret.rlink_left(U,src,dst,rel,l),rlink_au(U,src,dst,rel,l)):
  match l:
    case Interpret.RestrictedLink{a,b,au,bu,oa,ob,ir}: oa

def rlink_ob(-U: Data, -src: Vertex.Code<U>, -dst: Vertex.Code<U>,
    -rel: Vertex.Code<Pair.LinkPair<U,U>>, +l: Interpret.RestrictedLink<U,src,dst,rel>) ->
    Interpret.CarrierOwned(U,dst,Interpret.rlink_right(U,src,dst,rel,l),rlink_bu(U,src,dst,rel,l)):
  match l:
    case Interpret.RestrictedLink{a,b,au,bu,oa,ob,ir}: ob

def rlink_ir(-U: Data, -src: Vertex.Code<U>, -dst: Vertex.Code<U>,
    -rel: Vertex.Code<Pair.LinkPair<U,U>>, +l: Interpret.RestrictedLink<U,src,dst,rel>) ->
    Structural.Member<Pair.LinkPair<U,U>,rel,Pair.LinkPair{rlink_au(U,src,dst,rel,l),rlink_bu(U,src,dst,rel,l)}>:
  match l:
    case Interpret.RestrictedLink{a,b,au,bu,oa,ob,ir}: ir

def br_al(-U: Data, +arrow: Arrow.Code<U>, -s_v: Vertex.Code<U>, -t_v: Vertex.Code<U>,
    +br: Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arrow)>>) -> AmbientLink<U,arrow>:
  +rl: Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arrow)> =
    Vertex.unbox(Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arrow)>,br)
  Vertex.unbox(AmbientLink<U,arrow>,
    Structural.member_elem(Pair.LinkPair<U,U>,ambient_vertex(U,arrow),
      Pair.LinkPair{rlink_au(U,s_v,t_v,ambient_vertex(U,arrow),rl),rlink_bu(U,s_v,t_v,ambient_vertex(U,arrow),rl)},
      rlink_ir(U,s_v,t_v,ambient_vertex(U,arrow),rl)))

def br_lk(-U: Data, +arrow: Arrow.Code<U>, -s_v: Vertex.Code<U>, -t_v: Vertex.Code<U>,
    +br: Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arrow)>>) -> Arrow.Head(U,arrow):
  al_link(U,arrow,br_al(U,arrow,s_v,t_v,br))

def br_l0(-U: Data, +arrow: Arrow.Code<U>, -s_v: Vertex.Code<U>, -t_v: Vertex.Code<U>,
    +br: Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arrow)>>) -> Vertex.Carrier(U,Arrow.source(U,arrow)):
  al_left(U,arrow,br_al(U,arrow,s_v,t_v,br))

def br_r0(-U: Data, +arrow: Arrow.Code<U>, -s_v: Vertex.Code<U>, -t_v: Vertex.Code<U>,
    +br: Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arrow)>>) -> Vertex.Carrier(U,Arrow.target(U,arrow)):
  al_right(U,arrow,br_al(U,arrow,s_v,t_v,br))

def br_src_eq(-U: Data, +arrow: Arrow.Code<U>, -s_v: Vertex.Code<U>, -t_v: Vertex.Code<U>,
    +br: Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arrow)>>) ->
    ArrowSourceAt(U,arrow,br_lk(U,arrow,s_v,t_v,br),br_l0(U,arrow,s_v,t_v,br)):
  al_src_eq(U,arrow,br_al(U,arrow,s_v,t_v,br))

def br_tgt_eq(-U: Data, +arrow: Arrow.Code<U>, -s_v: Vertex.Code<U>, -t_v: Vertex.Code<U>,
    +br: Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arrow)>>) ->
    ArrowTargetAt(U,arrow,br_lk(U,arrow,s_v,t_v,br),br_r0(U,arrow,s_v,t_v,br)):
  al_tgt_eq(U,arrow,br_al(U,arrow,s_v,t_v,br))

def br_left_target(-U: Data, +arrow: Arrow.Code<U>, -s_v: Vertex.Code<U>, -t_v: Vertex.Code<U>,
    +br: Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arrow)>>) -> Vertex.Carrier(U,s_v):
  Interpret.rlink_left(U,s_v,t_v,ambient_vertex(U,arrow),
    Vertex.unbox(Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arrow)>,br))

def br_right_target(-U: Data, +arrow: Arrow.Code<U>, -s_v: Vertex.Code<U>, -t_v: Vertex.Code<U>,
    +br: Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arrow)>>) -> Vertex.Carrier(U,t_v):
  Interpret.rlink_right(U,s_v,t_v,ambient_vertex(U,arrow),
    Vertex.unbox(Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arrow)>,br))

def ambient_box_left_amb_eq(-U: Data, +arrow: Arrow.Code<U>, +s_v: Vertex.Code<U>,
    +src_eq: {Arrow.source(U,arrow) == s_v : Vertex.Code<U>},
    +au: U, +bu: U, +a: Vertex.Carrier(U,s_v), +oa: Interpret.CarrierOwned(U,s_v,a,au),
    +bal: Vertex.Box<AmbientLink<U,arrow>>,
    +eq_pair: {ambient_pair(U,arrow,Vertex.unbox(AmbientLink<U,arrow>,bal)) == Pair.LinkPair{au,bu} : Pair.LinkPair<U,U>}) ->
    Vertex.Equal(U,s_v,s_v,
      KeyCast.cast(U,Arrow.source(U,arrow),s_v,src_eq,al_left(U,arrow,Vertex.unbox(AmbientLink<U,arrow>,bal))),
      a):
  match bal:
    case Vertex.Box{AmbientLink{lk,l0,r0,lu0,ru0,se0,te0,lo0,ro0}}:
      +cl0: Vertex.Carrier(U,s_v) = KeyCast.cast(U,Arrow.source(U,arrow),s_v,src_eq,l0)
      Vertex.code_trans(Vertex.Carrier(U,s_v),U,Vertex.Carrier(U,s_v),U,
        Vertex.embedding(U,s_v),Fn.identity(U),Vertex.embedding(U,s_v),
        cl0,au,a,
        Vertex.code_trans(Vertex.Carrier(U,s_v),U,U,U,
          Vertex.embedding(U,s_v),Fn.identity(U),Fn.identity(U),cl0,lu0,au,
          Vertex.code_trans(Vertex.Carrier(U,s_v),Vertex.Carrier(U,Arrow.source(U,arrow)),U,U,
            Vertex.embedding(U,s_v),Vertex.embedding(U,Arrow.source(U,arrow)),Fn.identity(U),
            cl0,l0,lu0,KeyCast.image(U,Arrow.source(U,arrow),s_v,src_eq,l0),
            Interpret.owned_to_ambient(U,Arrow.source(U,arrow),l0,lu0,lo0)),
          Equal.cong(Pair.LinkPair<U,U>,U,Pair.left(U,U),Pair.LinkPair{lu0,ru0},Pair.LinkPair{au,bu},eq_pair)),
        Vertex.code_sym(Vertex.Carrier(U,s_v),U,U,Vertex.embedding(U,s_v),Fn.identity(U),a,au,
          Interpret.owned_to_ambient(U,s_v,a,au,oa)))

def ambient_box_right_amb_eq(-U: Data, +arrow: Arrow.Code<U>, +t_v: Vertex.Code<U>,
    +tgt_eq: {Arrow.target(U,arrow) == t_v : Vertex.Code<U>},
    +au: U, +bu: U, +b: Vertex.Carrier(U,t_v), +ob: Interpret.CarrierOwned(U,t_v,b,bu),
    +bal: Vertex.Box<AmbientLink<U,arrow>>,
    +eq_pair: {ambient_pair(U,arrow,Vertex.unbox(AmbientLink<U,arrow>,bal)) == Pair.LinkPair{au,bu} : Pair.LinkPair<U,U>}) ->
    Vertex.Equal(U,t_v,t_v,
      KeyCast.cast(U,Arrow.target(U,arrow),t_v,tgt_eq,al_right(U,arrow,Vertex.unbox(AmbientLink<U,arrow>,bal))),
      b):
  match bal:
    case Vertex.Box{AmbientLink{lk,l0,r0,lu0,ru0,se0,te0,lo0,ro0}}:
      +cr0: Vertex.Carrier(U,t_v) = KeyCast.cast(U,Arrow.target(U,arrow),t_v,tgt_eq,r0)
      Vertex.code_trans(Vertex.Carrier(U,t_v),U,Vertex.Carrier(U,t_v),U,
        Vertex.embedding(U,t_v),Fn.identity(U),Vertex.embedding(U,t_v),
        cr0,bu,b,
        Vertex.code_trans(Vertex.Carrier(U,t_v),U,U,U,
          Vertex.embedding(U,t_v),Fn.identity(U),Fn.identity(U),cr0,ru0,bu,
          Vertex.code_trans(Vertex.Carrier(U,t_v),Vertex.Carrier(U,Arrow.target(U,arrow)),U,U,
            Vertex.embedding(U,t_v),Vertex.embedding(U,Arrow.target(U,arrow)),Fn.identity(U),
            cr0,r0,ru0,KeyCast.image(U,Arrow.target(U,arrow),t_v,tgt_eq,r0),
            Interpret.owned_to_ambient(U,Arrow.target(U,arrow),r0,ru0,ro0)),
          Equal.cong(Pair.LinkPair<U,U>,U,Pair.right(U,U),Pair.LinkPair{lu0,ru0},Pair.LinkPair{au,bu},eq_pair)),
        Vertex.code_sym(Vertex.Carrier(U,t_v),U,U,Vertex.embedding(U,t_v),Fn.identity(U),b,bu,
          Interpret.owned_to_ambient(U,t_v,b,bu,ob)))

def br_left_amb_eq(-U: Data, +arrow: Arrow.Code<U>, +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>,
    +src_eq: {Arrow.source(U,arrow) == s_v : Vertex.Code<U>},
    +br: Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arrow)>>) ->
    Vertex.Equal(U,s_v,s_v,
      KeyCast.cast(U,Arrow.source(U,arrow),s_v,src_eq,br_l0(U,arrow,s_v,t_v,br)),
      br_left_target(U,arrow,s_v,t_v,br)):
  +rl: Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arrow)> =
    Vertex.unbox(Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arrow)>,br)
  +au: U = rlink_au(U,s_v,t_v,ambient_vertex(U,arrow),rl)
  +bu: U = rlink_bu(U,s_v,t_v,ambient_vertex(U,arrow),rl)
  +ir: Structural.Member<Pair.LinkPair<U,U>,ambient_vertex(U,arrow),Pair.LinkPair{au,bu}> =
    rlink_ir(U,s_v,t_v,ambient_vertex(U,arrow),rl)
  ambient_box_left_amb_eq(U,arrow,s_v,src_eq,au,bu,
    br_left_target(U,arrow,s_v,t_v,br),
    rlink_oa(U,s_v,t_v,ambient_vertex(U,arrow),rl),
    Structural.member_elem(Pair.LinkPair<U,U>,ambient_vertex(U,arrow),Pair.LinkPair{au,bu},ir),
    Structural.member_owned(Pair.LinkPair<U,U>,ambient_vertex(U,arrow),Pair.LinkPair{au,bu},ir))

def br_right_amb_eq(-U: Data, +arrow: Arrow.Code<U>, +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>,
    +tgt_eq: {Arrow.target(U,arrow) == t_v : Vertex.Code<U>},
    +br: Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arrow)>>) ->
    Vertex.Equal(U,t_v,t_v,
      KeyCast.cast(U,Arrow.target(U,arrow),t_v,tgt_eq,br_r0(U,arrow,s_v,t_v,br)),
      br_right_target(U,arrow,s_v,t_v,br)):
  +rl: Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arrow)> =
    Vertex.unbox(Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arrow)>,br)
  +au: U = rlink_au(U,s_v,t_v,ambient_vertex(U,arrow),rl)
  +bu: U = rlink_bu(U,s_v,t_v,ambient_vertex(U,arrow),rl)
  +ir: Structural.Member<Pair.LinkPair<U,U>,ambient_vertex(U,arrow),Pair.LinkPair{au,bu}> =
    rlink_ir(U,s_v,t_v,ambient_vertex(U,arrow),rl)
  ambient_box_right_amb_eq(U,arrow,t_v,tgt_eq,au,bu,
    br_right_target(U,arrow,s_v,t_v,br),
    rlink_ob(U,s_v,t_v,ambient_vertex(U,arrow),rl),
    Structural.member_elem(Pair.LinkPair<U,U>,ambient_vertex(U,arrow),Pair.LinkPair{au,bu},ir),
    Structural.member_owned(Pair.LinkPair<U,U>,ambient_vertex(U,arrow),Pair.LinkPair{au,bu},ir))

def ambient_box_left_member(-U: Data, +arrow: Arrow.Code<U>, +s_v: Vertex.Code<U>,
    +src_eq: {Arrow.source(U,arrow) == s_v : Vertex.Code<U>},
    +pu: U, +xu: U,
    +bal: Vertex.Box<AmbientLink<U,arrow>>,
    +eq_pair: {ambient_pair(U,arrow,Vertex.unbox(AmbientLink<U,arrow>,bal)) == Pair.LinkPair{pu,xu} : Pair.LinkPair<U,U>}) ->
    Structural.Member<U,s_v,pu>:
  match bal:
    case Vertex.Box{AmbientLink{lk,l,r,lu,ru,se,te,lo,ro}}:
      Structural.Member{
        KeyCast.cast(U,Arrow.source(U,arrow),s_v,src_eq,l),
        Vertex.code_trans(Vertex.Carrier(U,s_v),U,U,U,
          Vertex.embedding(U,s_v),Fn.identity(U),Fn.identity(U),
          KeyCast.cast(U,Arrow.source(U,arrow),s_v,src_eq,l),lu,pu,
          Vertex.code_trans(Vertex.Carrier(U,s_v),Vertex.Carrier(U,Arrow.source(U,arrow)),U,U,
            Vertex.embedding(U,s_v),Vertex.embedding(U,Arrow.source(U,arrow)),Fn.identity(U),
            KeyCast.cast(U,Arrow.source(U,arrow),s_v,src_eq,l),l,lu,
            KeyCast.image(U,Arrow.source(U,arrow),s_v,src_eq,l),
            Interpret.owned_to_ambient(U,Arrow.source(U,arrow),l,lu,lo)),
          Equal.cong(Pair.LinkPair<U,U>,U,Pair.left(U,U),Pair.LinkPair{lu,ru},Pair.LinkPair{pu,xu},eq_pair))}

def ambient_member_left_head(-U: Data, +arrow: Arrow.Code<U>, +s_v: Vertex.Code<U>,
    +src_eq: {Arrow.source(U,arrow) == s_v : Vertex.Code<U>},
    +pu: U, +xu: U,
    +mem: Structural.Member<Pair.LinkPair<U,U>,ambient_vertex(U,arrow),Pair.LinkPair{pu,xu}>) ->
    Structural.Member<U,s_v,pu>:
  ambient_box_left_member(U,arrow,s_v,src_eq,pu,xu,
    Structural.member_elem(Pair.LinkPair<U,U>,ambient_vertex(U,arrow),Pair.LinkPair{pu,xu},mem),
    Structural.member_owned(Pair.LinkPair<U,U>,ambient_vertex(U,arrow),Pair.LinkPair{pu,xu},mem))

def ambient_box_right_member(-U: Data, +arrow: Arrow.Code<U>, +t_v: Vertex.Code<U>,
    +tgt_eq: {Arrow.target(U,arrow) == t_v : Vertex.Code<U>},
    +pu: U, +xu: U,
    +bal: Vertex.Box<AmbientLink<U,arrow>>,
    +eq_pair: {ambient_pair(U,arrow,Vertex.unbox(AmbientLink<U,arrow>,bal)) == Pair.LinkPair{pu,xu} : Pair.LinkPair<U,U>}) ->
    Structural.Member<U,t_v,xu>:
  match bal:
    case Vertex.Box{AmbientLink{lk,l,r,lu,ru,se,te,lo,ro}}:
      Structural.Member{
        KeyCast.cast(U,Arrow.target(U,arrow),t_v,tgt_eq,r),
        Vertex.code_trans(Vertex.Carrier(U,t_v),U,U,U,
          Vertex.embedding(U,t_v),Fn.identity(U),Fn.identity(U),
          KeyCast.cast(U,Arrow.target(U,arrow),t_v,tgt_eq,r),ru,xu,
          Vertex.code_trans(Vertex.Carrier(U,t_v),Vertex.Carrier(U,Arrow.target(U,arrow)),U,U,
            Vertex.embedding(U,t_v),Vertex.embedding(U,Arrow.target(U,arrow)),Fn.identity(U),
            KeyCast.cast(U,Arrow.target(U,arrow),t_v,tgt_eq,r),r,ru,
            KeyCast.image(U,Arrow.target(U,arrow),t_v,tgt_eq,r),
            Interpret.owned_to_ambient(U,Arrow.target(U,arrow),r,ru,ro)),
          Equal.cong(Pair.LinkPair<U,U>,U,Pair.right(U,U),Pair.LinkPair{lu,ru},Pair.LinkPair{pu,xu},eq_pair))}

def ambient_member_right_head(-U: Data, +arrow: Arrow.Code<U>, +t_v: Vertex.Code<U>,
    +tgt_eq: {Arrow.target(U,arrow) == t_v : Vertex.Code<U>},
    +pu: U, +xu: U,
    +mem: Structural.Member<Pair.LinkPair<U,U>,ambient_vertex(U,arrow),Pair.LinkPair{pu,xu}>) ->
    Structural.Member<U,t_v,xu>:
  ambient_box_right_member(U,arrow,t_v,tgt_eq,pu,xu,
    Structural.member_elem(Pair.LinkPair<U,U>,ambient_vertex(U,arrow),Pair.LinkPair{pu,xu},mem),
    Structural.member_owned(Pair.LinkPair<U,U>,ambient_vertex(U,arrow),Pair.LinkPair{pu,xu},mem))

def empty_ambient_absurd(-U: Data, +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>, +pu: U, +xu: U,
    +mem: Structural.Member<Pair.LinkPair<U,U>,ambient_vertex(U,empty_arrow(U,s_v,t_v)),Pair.LinkPair{pu,xu}>) ->
    Empty:
  Vertex.unbox(Empty,
    al_link(U,empty_arrow(U,s_v,t_v),
      Vertex.unbox(AmbientLink<U,empty_arrow(U,s_v,t_v)>,
        Structural.member_elem(Pair.LinkPair<U,U>,ambient_vertex(U,empty_arrow(U,s_v,t_v)),Pair.LinkPair{pu,xu},mem))))

def unit_rel_code(-H: Data, -K: Data) -> Iso.Code<H,K>:
  Iso.Code{x => y => Unit}

def arrow_to_rel_forward_finish(-U: Data, +s0: Vertex.Code<U>, +t0: Vertex.Code<U>,
    +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>, -H: Data, -I: Data,
    -fs: H -> Vertex.Carrier(U,s0), -ft: H -> Vertex.Carrier(U,t0), +k: Fn.Code<H,I>,
    +src_eq: {s0 == s_v : Vertex.Code<U>}, +tgt_eq: {t0 == t_v : Vertex.Code<U>},
    +bx: Vertex.Box<H>,
    +a0: Vertex.Carrier(U,s0), +ha0: {a0 == fs(Vertex.unbox(H,bx)) : Vertex.Carrier(U,s0)},
    +b0: Vertex.Carrier(U,t0), +hb0: {b0 == ft(Vertex.unbox(H,bx)) : Vertex.Carrier(U,t0)},
    lu_obs: &lu: U -> Ambient.Equal(Vertex.Carrier(U,s0),U,U,Vertex.embedding(U,s0),Fn.identity(U),a0,lu),
    ru_obs: &ru: U -> Ambient.Equal(Vertex.Carrier(U,t0),U,U,Vertex.embedding(U,t0),Fn.identity(U),b0,ru)) ->
    (&br: Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>> ->
      Iso.Rel<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
        Vertex.Box<H>,
        Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>>,
        cast_span(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k},s_v,t_v,src_eq,tgt_eq),
        Arrow.wrap_span(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
          Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>,
          Interpret.rel_span(U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k}))),
        unit_rel_code(Vertex.Box<H>,
          Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>>),
        bx,br>):
  match lu_obs:
    case (+lu,olu_amb):
      match ru_obs:
        case (+ru,oru_amb):
          +arr: Arrow.Code<U> = Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k}
          +oa0: Interpret.CarrierOwned(U,s0,a0,lu) = Interpret.owned_from_ambient(U,s0,a0,lu,olu_amb)
          +ob0: Interpret.CarrierOwned(U,t0,b0,ru) = Interpret.owned_from_ambient(U,t0,b0,ru,oru_amb)
          +ca: Vertex.Carrier(U,s_v) = KeyCast.cast(U,s0,s_v,src_eq,a0)
          +cb: Vertex.Carrier(U,t_v) = KeyCast.cast(U,t0,t_v,tgt_eq,b0)
          +oca: Interpret.CarrierOwned(U,s_v,ca,lu) =
            Interpret.owned_from_ambient(U,s_v,ca,lu,
              Vertex.code_trans(Vertex.Carrier(U,s_v),Vertex.Carrier(U,s0),U,U,
                Vertex.embedding(U,s_v),Vertex.embedding(U,s0),Fn.identity(U),
                ca,a0,lu,KeyCast.image(U,s0,s_v,src_eq,a0),Interpret.owned_to_ambient(U,s0,a0,lu,oa0)))
          +ocb: Interpret.CarrierOwned(U,t_v,cb,ru) =
            Interpret.owned_from_ambient(U,t_v,cb,ru,
              Vertex.code_trans(Vertex.Carrier(U,t_v),Vertex.Carrier(U,t0),U,U,
                Vertex.embedding(U,t_v),Vertex.embedding(U,t0),Fn.identity(U),
                cb,b0,ru,KeyCast.image(U,t0,t_v,tgt_eq,b0),Interpret.owned_to_ambient(U,t0,b0,ru,ob0)))
          +al: AmbientLink<U,arr> =
            AmbientLink{bx,a0,b0,lu,ru,ha0,hb0,oa0,ob0}
          +mem: Structural.Member<Pair.LinkPair<U,U>,ambient_vertex(U,arr),Pair.LinkPair{lu,ru}> =
            Structural.Member{Vertex.Box{al},{==}}
          +rl: Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arr)> =
            Interpret.RestrictedLink{ca,cb,lu,ru,oca,ocb,mem}
          (Vertex.Box{rl},
           Iso.Rel{
             Iso.Witness{Unit{}},
             Ends.Ends{
               Equal.sym(Vertex.Carrier(U,s_v),ca,KeyCast.cast(U,s0,s_v,src_eq,fs(Vertex.unbox(H,bx))),
                 Equal.cong(Vertex.Carrier(U,s0),Vertex.Carrier(U,s_v),z => KeyCast.cast(U,s0,s_v,src_eq,z),
                   a0,fs(Vertex.unbox(H,bx)),ha0)),
               Equal.sym(Vertex.Carrier(U,t_v),cb,KeyCast.cast(U,t0,t_v,tgt_eq,ft(Vertex.unbox(H,bx))),
                 Equal.cong(Vertex.Carrier(U,t0),Vertex.Carrier(U,t_v),z => KeyCast.cast(U,t0,t_v,tgt_eq,z),
                   b0,ft(Vertex.unbox(H,bx)),hb0))
             }
           })

def arrow_to_rel_forward_step(-U: Data, +s0: Vertex.Code<U>, +t0: Vertex.Code<U>,
    +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>, -H: Data, -I: Data,
    -fs: H -> Vertex.Carrier(U,s0), -ft: H -> Vertex.Carrier(U,t0), +k: Fn.Code<H,I>,
    +src_eq: {s0 == s_v : Vertex.Code<U>}, +tgt_eq: {t0 == t_v : Vertex.Code<U>},
    vs0_live: Fn.Realizes(Vertex.Carrier(U,s0),U,Vertex.embedding(U,s0)),
    vt0_live: Fn.Realizes(Vertex.Carrier(U,t0),U,Vertex.embedding(U,t0)),
    +bx: Vertex.Box<H>,
    rs: &a0: Vertex.Carrier(U,s0) -> {a0 == fs(Vertex.unbox(H,bx)) : Vertex.Carrier(U,s0)},
    rt: &b0: Vertex.Carrier(U,t0) -> {b0 == ft(Vertex.unbox(H,bx)) : Vertex.Carrier(U,t0)}) ->
    (&br: Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>> ->
      Iso.Rel<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
        Vertex.Box<H>,
        Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>>,
        cast_span(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k},s_v,t_v,src_eq,tgt_eq),
        Arrow.wrap_span(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
          Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>,
          Interpret.rel_span(U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k}))),
        unit_rel_code(Vertex.Box<H>,
          Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>>),
        bx,br>):
  match rs:
    case (+a0,ha0):
      match rt:
        case (+b0,hb0):
          arrow_to_rel_forward_finish(U,s0,t0,s_v,t_v,H,I,fs,ft,k,src_eq,tgt_eq,bx,a0,ha0,b0,hb0,
            Structural.realize_to_ambient(Vertex.Carrier(U,s0),U,Vertex.embedding(U,s0),a0,vs0_live(a0)),
            Structural.realize_to_ambient(Vertex.Carrier(U,t0),U,Vertex.embedding(U,t0),b0,vt0_live(b0)))

def arrow_to_rel_back_one(-U: Data, +s0: Vertex.Code<U>, +t0: Vertex.Code<U>,
    +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>, -H: Data, -I: Data,
    -fs: H -> Vertex.Carrier(U,s0), -ft: H -> Vertex.Carrier(U,t0), +k: Fn.Code<H,I>,
    +src_eq: {s0 == s_v : Vertex.Code<U>}, +tgt_eq: {t0 == t_v : Vertex.Code<U>},
    inj_s: Ambient.Injective(Vertex.Carrier(U,s_v),U,Vertex.embedding(U,s_v)),
    inj_t: Ambient.Injective(Vertex.Carrier(U,t_v),U,Vertex.embedding(U,t_v)),
    +br: Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>>) ->
    (&bx: Vertex.Box<H> ->
      Iso.Rel<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
        Vertex.Box<H>,
        Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>>,
        cast_span(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k},s_v,t_v,src_eq,tgt_eq),
        Arrow.wrap_span(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
          Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>,
          Interpret.rel_span(U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k}))),
        unit_rel_code(Vertex.Box<H>,
          Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>>),
        bx,br>):
  +arr: Arrow.Code<U> = Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k}
  +lk: Vertex.Box<H> = br_lk(U,arr,s_v,t_v,br)
  +l0: Vertex.Carrier(U,s0) = br_l0(U,arr,s_v,t_v,br)
  +r0: Vertex.Carrier(U,t0) = br_r0(U,arr,s_v,t_v,br)
  +a: Vertex.Carrier(U,s_v) = br_left_target(U,arr,s_v,t_v,br)
  +b: Vertex.Carrier(U,t_v) = br_right_target(U,arr,s_v,t_v,br)
  (lk,
   Iso.Rel{
     Iso.Witness{Unit{}},
     Ends.Ends{
       Equal.trans(Vertex.Carrier(U,s_v),
         KeyCast.cast(U,s0,s_v,src_eq,fs(Vertex.unbox(H,lk))),
         KeyCast.cast(U,s0,s_v,src_eq,l0),a,
         Equal.sym(Vertex.Carrier(U,s_v),
           KeyCast.cast(U,s0,s_v,src_eq,l0),
           KeyCast.cast(U,s0,s_v,src_eq,fs(Vertex.unbox(H,lk))),
           Equal.cong(Vertex.Carrier(U,s0),Vertex.Carrier(U,s_v),z => KeyCast.cast(U,s0,s_v,src_eq,z),
             l0,fs(Vertex.unbox(H,lk)),br_src_eq(U,arr,s_v,t_v,br))),
         inj_s(KeyCast.cast(U,s0,s_v,src_eq,l0),a,br_left_amb_eq(U,arr,s_v,t_v,src_eq,br))),
       Equal.trans(Vertex.Carrier(U,t_v),
         KeyCast.cast(U,t0,t_v,tgt_eq,ft(Vertex.unbox(H,lk))),
         KeyCast.cast(U,t0,t_v,tgt_eq,r0),b,
         Equal.sym(Vertex.Carrier(U,t_v),
           KeyCast.cast(U,t0,t_v,tgt_eq,r0),
           KeyCast.cast(U,t0,t_v,tgt_eq,ft(Vertex.unbox(H,lk))),
           Equal.cong(Vertex.Carrier(U,t0),Vertex.Carrier(U,t_v),z => KeyCast.cast(U,t0,t_v,tgt_eq,z),
             r0,ft(Vertex.unbox(H,lk)),br_tgt_eq(U,arr,s_v,t_v,br))),
         inj_t(KeyCast.cast(U,t0,t_v,tgt_eq,r0),b,br_right_amb_eq(U,arr,s_v,t_v,tgt_eq,br)))
     }
   })

def pair_from_two_fwd(-A: Data, -B: Data, -H: Data, -K: Data,
    -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -rc: Iso.Code<H,K>,
    -x1: H, -x2: H,
    f1: &y1: K -> Iso.Rel<A,B,H,K,q,r,rc,x1,y1>,
    f2: &y2: K -> Iso.Rel<A,B,H,K,q,r,rc,x2,y2>) ->
    Iso.PairAt(A,B,H,K,q,r,rc,x1,x2):
  match f1:
    case (y1,r1):
      match f2:
        case (y2,r2):
          (y1,(y2,(r1,r2)))

def pair_from_two_bwd(-A: Data, -B: Data, -H: Data, -K: Data,
    -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -rc: Iso.Code<H,K>,
    -y1: K, -y2: K,
    b1: &x1: H -> Iso.Rel<A,B,H,K,q,r,rc,x1,y1>,
    b2: &x2: H -> Iso.Rel<A,B,H,K,q,r,rc,x2,y2>) ->
    Iso.BackAt(A,B,H,K,q,r,rc,y1,y2):
  match b1:
    case (x1,r1):
      match b2:
        case (x2,r2):
          (x1,(x2,(r1,r2)))

def rlink_key_of_ends(-U: Data, +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>,
    +rel: Vertex.Code<Pair.LinkPair<U,U>>,
    +y1: Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,rel>>,
    +y2: Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,rel>>,
    ends: Ends.Ends<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
      Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,rel>>,
      Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,rel>>,
      Arrow.wrap_span(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
        Interpret.RestrictedLink<U,s_v,t_v,rel>,Interpret.rel_span(U,s_v,t_v,rel)),
      Arrow.wrap_span(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
        Interpret.RestrictedLink<U,s_v,t_v,rel>,Interpret.rel_span(U,s_v,t_v,rel)),
      y1,y2>) ->
    Key.Same(Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,rel>>,
      Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v)>>,
      Arrow.wrap_key(Interpret.RestrictedLink<U,s_v,t_v,rel>,
        Pair.LinkPair<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v)>,Interpret.rel_key(U,s_v,t_v,rel)),
      y1,y2):
  Interpret.rel_set_valued_at(U,s_v,t_v,rel,y1,y2,ends)

def arrow_to_rel_paired_iso(-U: Data, +arrow: Arrow.Code<U>,
    +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>,
    +src_eq: {Arrow.source(U,arrow) == s_v : Vertex.Code<U>},
    +tgt_eq: {Arrow.target(U,arrow) == t_v : Vertex.Code<U>},
    avalids: Structural.Copies(5n,Arrow.Valid(U,arrow)),
    vs1: Vertex.Valid(U,s_v), vs2: Vertex.Valid(U,s_v),
    vt1: Vertex.Valid(U,t_v), vt2: Vertex.Valid(U,t_v),
    sv: Bridge.ArrowSetValued(U,arrow)) ->
    Iso.Iso<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
      Arrow.Head(U,arrow),
      Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arrow)>>,
      Arrow.Identity(U,arrow),
      Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v)>>,
      cast_span(U,arrow,s_v,t_v,src_eq,tgt_eq),
      Arrow.wrap_span(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
        Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arrow)>,
        Interpret.rel_span(U,s_v,t_v,ambient_vertex(U,arrow))),
      Arrow.key(U,arrow),
      Arrow.wrap_key(Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arrow)>,
        Pair.LinkPair<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v)>,
        Interpret.rel_key(U,s_v,t_v,ambient_vertex(U,arrow)))>:
  match arrow:
    case Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k}:
      match avalids:
        case (((vs0_1,vt0_1),((sl1,tl1),kr1)),(((vs0_2,vt0_2),((sl2,tl2),kr2)),(av3,(av4,(av5,avr))))):
                  +arr: Arrow.Code<U> = Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k}
                  +q1: Raw.Code<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),Vertex.Box<H>> =
                    cast_span(U,arr,s_v,t_v,src_eq,tgt_eq)
                  +q2: Raw.Code<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
                    Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arr)>>> =
                    Arrow.wrap_span(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
                      Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arr)>,
                      Interpret.rel_span(U,s_v,t_v,ambient_vertex(U,arr)))
                  +rc: Iso.Code<Vertex.Box<H>,Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arr)>>> =
                    unit_rel_code(Vertex.Box<H>,Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arr)>>)
                  resp1: Key.Respect(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
                      Vertex.Box<H>,Vertex.Box<I>,q1,Arrow.wrap_key(H,I,k)) =
                    cast_span_respect(U,arr,s_v,t_v,src_eq,tgt_eq,av3)
                  sv_cast: Unary.SetValued(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
                      Vertex.Box<H>,Vertex.Box<I>,q1,Arrow.wrap_key(H,I,k)) =
                    cast_span_set_valued(U,arr,s_v,t_v,src_eq,tgt_eq,av4,av5,sv)
                  Iso.Iso{
                    rc,
                    x1 => x2 =>
                      pair_from_two_fwd(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
                        Vertex.Box<H>,Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arr)>>,
                        q1,q2,rc,x1,x2,
                        arrow_to_rel_forward_step(U,s0,t0,s_v,t_v,H,I,fs,ft,k,src_eq,tgt_eq,
                          Interpret.vertex_live(U,s0,vs0_1),Interpret.vertex_live(U,t0,vt0_1),x1,sl1(x1),tl1(x1)),
                        arrow_to_rel_forward_step(U,s0,t0,s_v,t_v,H,I,fs,ft,k,src_eq,tgt_eq,
                          Interpret.vertex_live(U,s0,vs0_2),Interpret.vertex_live(U,t0,vt0_2),x2,sl2(x2),tl2(x2))),
                    y1 => y2 =>
                      pair_from_two_bwd(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
                        Vertex.Box<H>,Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arr)>>,
                        q1,q2,rc,y1,y2,
                        arrow_to_rel_back_one(U,s0,t0,s_v,t_v,H,I,fs,ft,k,src_eq,tgt_eq,
                          Interpret.vertex_inj(U,s_v,vs1),Interpret.vertex_inj(U,t_v,vt1),y1),
                        arrow_to_rel_back_one(U,s0,t0,s_v,t_v,H,I,fs,ft,k,src_eq,tgt_eq,
                          Interpret.vertex_inj(U,s_v,vs2),Interpret.vertex_inj(U,t_v,vt2),y2)),
                    x1 => x2 => y1 => y2 => same => rel1 => rel2 =>
                      rlink_key_of_ends(U,s_v,t_v,ambient_vertex(U,arr),y1,y2,
                        Ends.ends_trans(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
                          Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arr)>>,
                          Vertex.Box<H>,
                          Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arr)>>,
                          q2,q1,q2,y1,x1,y2,
                          Ends.ends_sym(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
                            Vertex.Box<H>,Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arr)>>,
                            q1,q2,x1,y1,Iso.endpoints(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
                              Vertex.Box<H>,Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arr)>>,
                              q1,q2,rc,x1,y1,rel1)),
                          Ends.ends_trans(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
                            Vertex.Box<H>,Vertex.Box<H>,
                            Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arr)>>,
                            q1,q1,q2,x1,x2,y2,
                            resp1(x1,x2,same),
                            Iso.endpoints(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
                              Vertex.Box<H>,Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arr)>>,
                              q1,q2,rc,x2,y2,rel2)))),
                    x1 => x2 => y1 => y2 => same => rel1 => rel2 =>
                      sv_cast(x1,x2,
                        IsoUnary.pull_ends(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
                          Vertex.Box<H>,Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arr)>>,
                          q1,q2,x1,x2,y1,y2,
                          Interpret.rel_wrap_respect(U,s_v,t_v,ambient_vertex(U,arr))(y1,y2,same),
                          Iso.endpoints(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
                            Vertex.Box<H>,Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arr)>>,
                            q1,q2,rc,x1,y1,rel1),
                          Iso.endpoints(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
                            Vertex.Box<H>,Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arr)>>,
                            q1,q2,rc,x2,y2,rel2)))
                  }

# Batched carrier injectivity + batch realization for BatchedIso on head_iso.
def VecAmbientEq(-U: Data, +v: Vertex.Code<U>, +len: Nat,
    +xs: Finite.Vec(Vertex.Carrier(U,v),len),
    +ys: Finite.Vec(Vertex.Carrier(U,v),len)) -> Data:
  match len:
    case 0n: Unit
    case 1n+p:
      match xs:
        case Finite.Cell{x,xt}:
          match ys:
            case Finite.Cell{y,yt}:
              Finite.Cell<Vertex.Equal(U,v,v,x,y),VecAmbientEq(U,v,p,xt,yt)>

def VecCarrierEq(-A: Data, +len: Nat, +xs: Finite.Vec(A,len), +ys: Finite.Vec(A,len)) -> Data:
  match len:
    case 0n: Unit
    case 1n+p:
      match xs:
        case Finite.Cell{x,xt}:
          match ys:
            case Finite.Cell{y,yt}:
              Finite.Cell<{x == y : A},VecCarrierEq(A,p,xt,yt)>

def BatchInjective(-U: Data, +v: Vertex.Code<U>) -> Type:
  @+len: Nat -> @+xs: Finite.Vec(Vertex.Carrier(U,v),len) -> @+ys: Finite.Vec(Vertex.Carrier(U,v),len) ->
    VecAmbientEq(U,v,len,xs,ys) -> VecCarrierEq(Vertex.Carrier(U,v),len,xs,ys)

def BatchArrowRealizes(-U: Data, +arrow: Arrow.Code<U>) -> Type:
  (Structural.BatchRealizes(Arrow.Head(U,arrow),Vertex.Carrier(U,Arrow.source(U,arrow)),
     Raw.source(Vertex.Carrier(U,Arrow.source(U,arrow)),Vertex.Carrier(U,Arrow.target(U,arrow)),Arrow.Head(U,arrow),Arrow.span(U,arrow))) &
   Structural.BatchRealizes(Arrow.Head(U,arrow),Vertex.Carrier(U,Arrow.target(U,arrow)),
     Raw.target(Vertex.Carrier(U,Arrow.source(U,arrow)),Vertex.Carrier(U,Arrow.target(U,arrow)),Arrow.Head(U,arrow),Arrow.span(U,arrow)))) &
  (Structural.BatchRealizes(Vertex.Carrier(U,Arrow.source(U,arrow)),U,Vertex.embedding(U,Arrow.source(U,arrow))) &
   Structural.BatchRealizes(Vertex.Carrier(U,Arrow.target(U,arrow)),U,Vertex.embedding(U,Arrow.target(U,arrow))))

def empty_batch_arrow_realizes_vec(-A: Data, +len: Nat, +xs: Finite.Vec(Vertex.Box<Empty>,len)) ->
    (&ys: Finite.Vec(A,len) ->
      Structural.VecAtFn(Vertex.Box<Empty>,A,bx => Index.absurd(A,Vertex.unbox(Empty,bx)),len,xs,ys)):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+p:
      match xs:
        case Finite.Cell{bx,rest}:
          Index.absurd(
            (&ys: Finite.Vec(A,1n+p) ->
              Structural.VecAtFn(Vertex.Box<Empty>,A,z => Index.absurd(A,Vertex.unbox(Empty,z)),1n+p,Finite.Cell{bx,rest},ys)),
            Vertex.unbox(Empty,bx))

def batch_forth_zip_head(-U: Data, +s0: Vertex.Code<U>, +t0: Vertex.Code<U>,
    +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>, -H: Data, -I: Data,
    -fs: H -> Vertex.Carrier(U,s0), -ft: H -> Vertex.Carrier(U,t0), +k: Fn.Code<H,I>,
    +src_eq: {s0 == s_v : Vertex.Code<U>}, +tgt_eq: {t0 == t_v : Vertex.Code<U>},
    +p: Nat,
    +bx: Vertex.Box<H>, +xt: Finite.Vec(Vertex.Box<H>,p),
    +yt: Finite.Vec(Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>>,p),
    rt: Batch.Related(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
      Vertex.Box<H>,
      Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>>,
      cast_span(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k},s_v,t_v,src_eq,tgt_eq),
      Arrow.wrap_span(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
        Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>,
        Interpret.rel_span(U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k}))),
      unit_rel_code(Vertex.Box<H>,
        Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>>),
      p,xt,yt),
    hd: &br: Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>> ->
      Iso.Rel<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
        Vertex.Box<H>,
        Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>>,
        cast_span(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k},s_v,t_v,src_eq,tgt_eq),
        Arrow.wrap_span(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
          Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>,
          Interpret.rel_span(U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k}))),
        unit_rel_code(Vertex.Box<H>,
          Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>>),
        bx,br>) ->
    Batch.ForwardAt(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
      Vertex.Box<H>,
      Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>>,
      cast_span(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k},s_v,t_v,src_eq,tgt_eq),
      Arrow.wrap_span(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
        Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>,
        Interpret.rel_span(U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k}))),
      unit_rel_code(Vertex.Box<H>,
        Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>>),
      1n+p,Finite.Cell{bx,xt}):
  match hd:
    case (+br,r0):
      (Finite.Cell{br,yt},Finite.Cell{r0,rt})

def batch_forth_zip_cons(-U: Data, +s0: Vertex.Code<U>, +t0: Vertex.Code<U>,
    +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>, -H: Data, -I: Data,
    -fs: H -> Vertex.Carrier(U,s0), -ft: H -> Vertex.Carrier(U,t0), +k: Fn.Code<H,I>,
    +src_eq: {s0 == s_v : Vertex.Code<U>}, +tgt_eq: {t0 == t_v : Vertex.Code<U>},
    +p: Nat,
    +bx: Vertex.Box<H>, +xt: Finite.Vec(Vertex.Box<H>,p),
    +a0: Vertex.Carrier(U,s0), +ha0: {a0 == fs(Vertex.unbox(H,bx)) : Vertex.Carrier(U,s0)},
    +b0: Vertex.Carrier(U,t0), +hb0: {b0 == ft(Vertex.unbox(H,bx)) : Vertex.Carrier(U,t0)},
    lu_obs: &lu: U -> Ambient.Equal(Vertex.Carrier(U,s0),U,U,Vertex.embedding(U,s0),Fn.identity(U),a0,lu),
    ru_obs: &ru: U -> Ambient.Equal(Vertex.Carrier(U,t0),U,U,Vertex.embedding(U,t0),Fn.identity(U),b0,ru),
    tail: Batch.ForwardAt(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
      Vertex.Box<H>,
      Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>>,
      cast_span(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k},s_v,t_v,src_eq,tgt_eq),
      Arrow.wrap_span(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
        Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>,
        Interpret.rel_span(U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k}))),
      unit_rel_code(Vertex.Box<H>,
        Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>>),
      p,xt)) ->
    Batch.ForwardAt(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
      Vertex.Box<H>,
      Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>>,
      cast_span(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k},s_v,t_v,src_eq,tgt_eq),
      Arrow.wrap_span(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
        Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>,
        Interpret.rel_span(U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k}))),
      unit_rel_code(Vertex.Box<H>,
        Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>>),
      1n+p,Finite.Cell{bx,xt}):
  match tail:
    case (+yt,rt):
      batch_forth_zip_head(U,s0,t0,s_v,t_v,H,I,fs,ft,k,src_eq,tgt_eq,p,bx,xt,yt,rt,
        arrow_to_rel_forward_finish(U,s0,t0,s_v,t_v,H,I,fs,ft,k,src_eq,tgt_eq,bx,a0,ha0,b0,hb0,lu_obs,ru_obs))

def VecEmbeddingAt(-U: Data, +v: Vertex.Code<U>, +len: Nat,
    +as0: Finite.Vec(Vertex.Carrier(U,v),len), +lus: Finite.Vec(U,len)) -> Data:
  match len:
    case 0n: Unit
    case 1n+p:
      match as0 lus:
        case Finite.Cell{a0,at0} Finite.Cell{lu,lut}:
          Finite.Cell<Interpret.CarrierOwned(U,v,a0,lu),VecEmbeddingAt(U,v,p,at0,lut)>

def vec_at_fn_to_embedding_go(-U: Data, -Av: Data, -ev: Av -> U, +len: Nat,
    +as0: Finite.Vec(Vertex.Box<Av>,len), +lus: Finite.Vec(U,len),
    h: Structural.VecAtFn(Vertex.Box<Av>,U,x => ev(Vertex.unbox(Av,x)),len,as0,lus)) ->
    VecEmbeddingAt(U,Vertex.Code{Av,Fn.Code{ev}},len,as0,lus):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match as0:
        case Finite.Cell{a0,at0}:
          match lus:
            case Finite.Cell{lu,lut}:
              match h:
                case Finite.Cell{heq,ht}:
                  Finite.Cell{
                    Equal.sym(U,lu,ev(Vertex.unbox(Av,a0)),heq),
                    vec_at_fn_to_embedding_go(U,Av,ev,p,at0,lut,ht)
                  }

def vec_at_to_embedding_at(-U: Data, +v: Vertex.Code<U>, +len: Nat,
    +as0: Finite.Vec(Vertex.Carrier(U,v),len), +lus: Finite.Vec(U,len),
    h: Structural.VecAt(Vertex.Carrier(U,v),U,Vertex.embedding(U,v),len,as0,lus)) ->
    VecEmbeddingAt(U,v,len,as0,lus):
  match v:
    case Vertex.Code{Av,Fn.Code{ev}}:
      vec_at_fn_to_embedding_go(U,Av,ev,len,as0,lus,h)

def batch_forth_zip(-U: Data, +s0: Vertex.Code<U>, +t0: Vertex.Code<U>,
    +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>, -H: Data, -I: Data,
    -fs: H -> Vertex.Carrier(U,s0), -ft: H -> Vertex.Carrier(U,t0), +k: Fn.Code<H,I>,
    +src_eq: {s0 == s_v : Vertex.Code<U>}, +tgt_eq: {t0 == t_v : Vertex.Code<U>},
    +len: Nat,
    +xs: Finite.Vec(Vertex.Box<H>,len),
    +as0: Finite.Vec(Vertex.Carrier(U,s0),len),
    has: Structural.VecAtFn(Vertex.Box<H>,Vertex.Carrier(U,s0),x => fs(Vertex.unbox(H,x)),len,xs,as0),
    +bs0: Finite.Vec(Vertex.Carrier(U,t0),len),
    hbs: Structural.VecAtFn(Vertex.Box<H>,Vertex.Carrier(U,t0),x => ft(Vertex.unbox(H,x)),len,xs,bs0),
    +lus: Finite.Vec(U,len),
    hlus: VecEmbeddingAt(U,s0,len,as0,lus),
    +rus: Finite.Vec(U,len),
    hrus: VecEmbeddingAt(U,t0,len,bs0,rus)) ->
    Batch.ForwardAt(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
      Vertex.Box<H>,
      Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>>,
      cast_span(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k},s_v,t_v,src_eq,tgt_eq),
      Arrow.wrap_span(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
        Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>,
        Interpret.rel_span(U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k}))),
      unit_rel_code(Vertex.Box<H>,
        Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>>),
      len,xs):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+p:
      match xs:
        case Finite.Cell{bx,xt}:
          match as0:
            case Finite.Cell{a0,at0}:
              match has:
                case Finite.Cell{ha0,hat0}:
                  match bs0:
                    case Finite.Cell{b0,bt0}:
                      match hbs:
                        case Finite.Cell{hb0,hbt0}:
                          match lus:
                            case Finite.Cell{lu,lut}:
                              match hlus:
                                case Finite.Cell{hlu,hlut}:
                                  match rus:
                                    case Finite.Cell{ru,rut}:
                                      match hrus:
                                        case Finite.Cell{hru,hrut}:
                                          batch_forth_zip_cons(U,s0,t0,s_v,t_v,H,I,fs,ft,k,src_eq,tgt_eq,p,
                                            bx,xt,a0,ha0,b0,hb0,
                                            (lu,Interpret.owned_to_ambient(U,s0,a0,lu,hlu)),
                                            (ru,Interpret.owned_to_ambient(U,t0,b0,ru,hru)),
                                            batch_forth_zip(U,s0,t0,s_v,t_v,H,I,fs,ft,k,src_eq,tgt_eq,p,xt,at0,hat0,bt0,hbt0,lut,hlut,rut,hrut))

def batch_forth_step2(-U: Data, +s0: Vertex.Code<U>, +t0: Vertex.Code<U>,
    +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>, -H: Data, -I: Data,
    -fs: H -> Vertex.Carrier(U,s0), -ft: H -> Vertex.Carrier(U,t0), +k: Fn.Code<H,I>,
    +src_eq: {s0 == s_v : Vertex.Code<U>}, +tgt_eq: {t0 == t_v : Vertex.Code<U>},
    +len: Nat, +xs: Finite.Vec(Vertex.Box<H>,len),
    +as0: Finite.Vec(Vertex.Carrier(U,s0),len),
    has: Structural.VecAtFn(Vertex.Box<H>,Vertex.Carrier(U,s0),x => fs(Vertex.unbox(H,x)),len,xs,as0),
    +bs0: Finite.Vec(Vertex.Carrier(U,t0),len),
    hbs: Structural.VecAtFn(Vertex.Box<H>,Vertex.Carrier(U,t0),x => ft(Vertex.unbox(H,x)),len,xs,bs0),
    rlu: &lus: Finite.Vec(U,len) -> Structural.VecAt(Vertex.Carrier(U,s0),U,Vertex.embedding(U,s0),len,as0,lus),
    rru: &rus: Finite.Vec(U,len) -> Structural.VecAt(Vertex.Carrier(U,t0),U,Vertex.embedding(U,t0),len,bs0,rus)) ->
    Batch.ForwardAt(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
      Vertex.Box<H>,
      Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>>,
      cast_span(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k},s_v,t_v,src_eq,tgt_eq),
      Arrow.wrap_span(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
        Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>,
        Interpret.rel_span(U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k}))),
      unit_rel_code(Vertex.Box<H>,
        Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>>),
      len,xs):
  match rlu:
    case (+lus,hlus):
      match rru:
        case (+rus,hrus):
          batch_forth_zip(U,s0,t0,s_v,t_v,H,I,fs,ft,k,src_eq,tgt_eq,len,xs,as0,has,bs0,hbs,
            lus,vec_at_to_embedding_at(U,s0,len,as0,lus,hlus),
            rus,vec_at_to_embedding_at(U,t0,len,bs0,rus,hrus))

def batch_forth_step1(-U: Data, +s0: Vertex.Code<U>, +t0: Vertex.Code<U>,
    +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>, -H: Data, -I: Data,
    -fs: H -> Vertex.Carrier(U,s0), -ft: H -> Vertex.Carrier(U,t0), +k: Fn.Code<H,I>,
    +src_eq: {s0 == s_v : Vertex.Code<U>}, +tgt_eq: {t0 == t_v : Vertex.Code<U>},
    bel: Structural.BatchRealizes(Vertex.Carrier(U,s0),U,Vertex.embedding(U,s0)),
    ber: Structural.BatchRealizes(Vertex.Carrier(U,t0),U,Vertex.embedding(U,t0)),
    +len: Nat, +xs: Finite.Vec(Vertex.Box<H>,len),
    ras: &as0: Finite.Vec(Vertex.Carrier(U,s0),len) -> Structural.VecAtFn(Vertex.Box<H>,Vertex.Carrier(U,s0),x => fs(Vertex.unbox(H,x)),len,xs,as0),
    rbs: &bs0: Finite.Vec(Vertex.Carrier(U,t0),len) -> Structural.VecAtFn(Vertex.Box<H>,Vertex.Carrier(U,t0),x => ft(Vertex.unbox(H,x)),len,xs,bs0)) ->
    Batch.ForwardAt(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
      Vertex.Box<H>,
      Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>>,
      cast_span(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k},s_v,t_v,src_eq,tgt_eq),
      Arrow.wrap_span(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
        Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>,
        Interpret.rel_span(U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k}))),
      unit_rel_code(Vertex.Box<H>,
        Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>>),
      len,xs):
  match ras:
    case (+as0,has):
      match rbs:
        case (+bs0,hbs):
          batch_forth_step2(U,s0,t0,s_v,t_v,H,I,fs,ft,k,src_eq,tgt_eq,len,xs,as0,has,bs0,hbs,bel(len,as0),ber(len,bs0))

def batch_back_extract_links(-U: Data, +s0: Vertex.Code<U>, +t0: Vertex.Code<U>,
    +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>, -H: Data, -I: Data,
    -fs: H -> Vertex.Carrier(U,s0), -ft: H -> Vertex.Carrier(U,t0), +k: Fn.Code<H,I>,
    +len: Nat,
    +ys: Finite.Vec(Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>>,len)) ->
    Finite.Vec(Vertex.Box<H>,len):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match ys:
        case Finite.Cell{br,yt}:
          Finite.Cell{
            br_lk(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k},s_v,t_v,br),
            batch_back_extract_links(U,s0,t0,s_v,t_v,H,I,fs,ft,k,p,yt)}

def batch_back_cast_lefts(-U: Data, +s0: Vertex.Code<U>, +t0: Vertex.Code<U>,
    +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>, -H: Data, -I: Data,
    -fs: H -> Vertex.Carrier(U,s0), -ft: H -> Vertex.Carrier(U,t0), +k: Fn.Code<H,I>,
    +src_eq: {s0 == s_v : Vertex.Code<U>},
    +len: Nat,
    +ys: Finite.Vec(Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>>,len)) ->
    Finite.Vec(Vertex.Carrier(U,s_v),len):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match ys:
        case Finite.Cell{br,yt}:
          Finite.Cell{
            KeyCast.cast(U,s0,s_v,src_eq,br_l0(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k},s_v,t_v,br)),
            batch_back_cast_lefts(U,s0,t0,s_v,t_v,H,I,fs,ft,k,src_eq,p,yt)}

def batch_back_target_lefts(-U: Data, +s0: Vertex.Code<U>, +t0: Vertex.Code<U>,
    +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>, -H: Data, -I: Data,
    -fs: H -> Vertex.Carrier(U,s0), -ft: H -> Vertex.Carrier(U,t0), +k: Fn.Code<H,I>,
    +len: Nat,
    +ys: Finite.Vec(Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>>,len)) ->
    Finite.Vec(Vertex.Carrier(U,s_v),len):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match ys:
        case Finite.Cell{br,yt}:
          Finite.Cell{
            br_left_target(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k},s_v,t_v,br),
            batch_back_target_lefts(U,s0,t0,s_v,t_v,H,I,fs,ft,k,p,yt)}

def batch_back_left_amb_eq(-U: Data, +s0: Vertex.Code<U>, +t0: Vertex.Code<U>,
    +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>, -H: Data, -I: Data,
    -fs: H -> Vertex.Carrier(U,s0), -ft: H -> Vertex.Carrier(U,t0), +k: Fn.Code<H,I>,
    +src_eq: {s0 == s_v : Vertex.Code<U>},
    +len: Nat,
    +ys: Finite.Vec(Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>>,len)) ->
    VecAmbientEq(U,s_v,len,
      batch_back_cast_lefts(U,s0,t0,s_v,t_v,H,I,fs,ft,k,src_eq,len,ys),
      batch_back_target_lefts(U,s0,t0,s_v,t_v,H,I,fs,ft,k,len,ys)):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match ys:
        case Finite.Cell{br,yt}:
          Finite.Cell{
            br_left_amb_eq(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k},s_v,t_v,src_eq,br),
            batch_back_left_amb_eq(U,s0,t0,s_v,t_v,H,I,fs,ft,k,src_eq,p,yt)}

def batch_back_cast_rights(-U: Data, +s0: Vertex.Code<U>, +t0: Vertex.Code<U>,
    +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>, -H: Data, -I: Data,
    -fs: H -> Vertex.Carrier(U,s0), -ft: H -> Vertex.Carrier(U,t0), +k: Fn.Code<H,I>,
    +tgt_eq: {t0 == t_v : Vertex.Code<U>},
    +len: Nat,
    +ys: Finite.Vec(Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>>,len)) ->
    Finite.Vec(Vertex.Carrier(U,t_v),len):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match ys:
        case Finite.Cell{br,yt}:
          Finite.Cell{
            KeyCast.cast(U,t0,t_v,tgt_eq,br_r0(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k},s_v,t_v,br)),
            batch_back_cast_rights(U,s0,t0,s_v,t_v,H,I,fs,ft,k,tgt_eq,p,yt)}

def batch_back_target_rights(-U: Data, +s0: Vertex.Code<U>, +t0: Vertex.Code<U>,
    +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>, -H: Data, -I: Data,
    -fs: H -> Vertex.Carrier(U,s0), -ft: H -> Vertex.Carrier(U,t0), +k: Fn.Code<H,I>,
    +len: Nat,
    +ys: Finite.Vec(Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>>,len)) ->
    Finite.Vec(Vertex.Carrier(U,t_v),len):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match ys:
        case Finite.Cell{br,yt}:
          Finite.Cell{
            br_right_target(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k},s_v,t_v,br),
            batch_back_target_rights(U,s0,t0,s_v,t_v,H,I,fs,ft,k,p,yt)}

def batch_back_right_amb_eq(-U: Data, +s0: Vertex.Code<U>, +t0: Vertex.Code<U>,
    +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>, -H: Data, -I: Data,
    -fs: H -> Vertex.Carrier(U,s0), -ft: H -> Vertex.Carrier(U,t0), +k: Fn.Code<H,I>,
    +tgt_eq: {t0 == t_v : Vertex.Code<U>},
    +len: Nat,
    +ys: Finite.Vec(Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>>,len)) ->
    VecAmbientEq(U,t_v,len,
      batch_back_cast_rights(U,s0,t0,s_v,t_v,H,I,fs,ft,k,tgt_eq,len,ys),
      batch_back_target_rights(U,s0,t0,s_v,t_v,H,I,fs,ft,k,len,ys)):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match ys:
        case Finite.Cell{br,yt}:
          Finite.Cell{
            br_right_amb_eq(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k},s_v,t_v,tgt_eq,br),
            batch_back_right_amb_eq(U,s0,t0,s_v,t_v,H,I,fs,ft,k,tgt_eq,p,yt)}

def batch_back_assemble(-U: Data, +s0: Vertex.Code<U>, +t0: Vertex.Code<U>,
    +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>, -H: Data, -I: Data,
    -fs: H -> Vertex.Carrier(U,s0), -ft: H -> Vertex.Carrier(U,t0), +k: Fn.Code<H,I>,
    +src_eq: {s0 == s_v : Vertex.Code<U>}, +tgt_eq: {t0 == t_v : Vertex.Code<U>},
    +len: Nat,
    +ys: Finite.Vec(Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>>,len),
    eqs_l: VecCarrierEq(Vertex.Carrier(U,s_v),len,
      batch_back_cast_lefts(U,s0,t0,s_v,t_v,H,I,fs,ft,k,src_eq,len,ys),
      batch_back_target_lefts(U,s0,t0,s_v,t_v,H,I,fs,ft,k,len,ys)),
    eqs_r: VecCarrierEq(Vertex.Carrier(U,t_v),len,
      batch_back_cast_rights(U,s0,t0,s_v,t_v,H,I,fs,ft,k,tgt_eq,len,ys),
      batch_back_target_rights(U,s0,t0,s_v,t_v,H,I,fs,ft,k,len,ys))) ->
    Batch.Related(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
      Vertex.Box<H>,
      Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>>,
      cast_span(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k},s_v,t_v,src_eq,tgt_eq),
      Arrow.wrap_span(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
        Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>,
        Interpret.rel_span(U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k}))),
      unit_rel_code(Vertex.Box<H>,
        Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k})>>),
      len,
      batch_back_extract_links(U,s0,t0,s_v,t_v,H,I,fs,ft,k,len,ys),
      ys):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match ys:
        case Finite.Cell{br,yt}:
          match eqs_l:
            case Finite.Cell{ea_c,eqs_lt}:
              match eqs_r:
                case Finite.Cell{eb_c,eqs_rt}:
                  +arr: Arrow.Code<U> = Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k}
                  +lk: Vertex.Box<H> = br_lk(U,arr,s_v,t_v,br)
                  +l0: Vertex.Carrier(U,s0) = br_l0(U,arr,s_v,t_v,br)
                  +r0: Vertex.Carrier(U,t0) = br_r0(U,arr,s_v,t_v,br)
                  +a: Vertex.Carrier(U,s_v) = br_left_target(U,arr,s_v,t_v,br)
                  +b: Vertex.Carrier(U,t_v) = br_right_target(U,arr,s_v,t_v,br)
                  Finite.Cell{
                    Iso.Rel{
                      Iso.Witness{Unit{}},
                      Ends.Ends{
                        Equal.trans(Vertex.Carrier(U,s_v),
                          KeyCast.cast(U,s0,s_v,src_eq,fs(Vertex.unbox(H,lk))),
                          KeyCast.cast(U,s0,s_v,src_eq,l0),a,
                          Equal.sym(Vertex.Carrier(U,s_v),
                            KeyCast.cast(U,s0,s_v,src_eq,l0),
                            KeyCast.cast(U,s0,s_v,src_eq,fs(Vertex.unbox(H,lk))),
                            Equal.cong(Vertex.Carrier(U,s0),Vertex.Carrier(U,s_v),z => KeyCast.cast(U,s0,s_v,src_eq,z),
                              l0,fs(Vertex.unbox(H,lk)),br_src_eq(U,arr,s_v,t_v,br))),
                          ea_c),
                        Equal.trans(Vertex.Carrier(U,t_v),
                          KeyCast.cast(U,t0,t_v,tgt_eq,ft(Vertex.unbox(H,lk))),
                          KeyCast.cast(U,t0,t_v,tgt_eq,r0),b,
                          Equal.sym(Vertex.Carrier(U,t_v),
                            KeyCast.cast(U,t0,t_v,tgt_eq,r0),
                            KeyCast.cast(U,t0,t_v,tgt_eq,ft(Vertex.unbox(H,lk))),
                            Equal.cong(Vertex.Carrier(U,t0),Vertex.Carrier(U,t_v),z => KeyCast.cast(U,t0,t_v,tgt_eq,z),
                              r0,ft(Vertex.unbox(H,lk)),br_tgt_eq(U,arr,s_v,t_v,br))),
                          eb_c)
                      }
                    },
                    batch_back_assemble(U,s0,t0,s_v,t_v,H,I,fs,ft,k,src_eq,tgt_eq,p,yt,eqs_lt,eqs_rt)
                  }

def arrow_to_rel_batched_iso(-U: Data, +arrow: Arrow.Code<U>,
    +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>,
    +src_eq: {Arrow.source(U,arrow) == s_v : Vertex.Code<U>},
    +tgt_eq: {Arrow.target(U,arrow) == t_v : Vertex.Code<U>},
    av1: Arrow.Valid(U,arrow), av2: Arrow.Valid(U,arrow), av3: Arrow.Valid(U,arrow),
    bar: BatchArrowRealizes(U,arrow),
    binj_s: BatchInjective(U,s_v),
    binj_t: BatchInjective(U,t_v),
    sv: Bridge.ArrowSetValued(U,arrow)) ->
    BatchedIso.Iso<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
      Arrow.Head(U,arrow),
      Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arrow)>>,
      Arrow.Identity(U,arrow),
      Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v)>>,
      cast_span(U,arrow,s_v,t_v,src_eq,tgt_eq),
      Arrow.wrap_span(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
        Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arrow)>,
        Interpret.rel_span(U,s_v,t_v,ambient_vertex(U,arrow))),
      Arrow.key(U,arrow),
      Arrow.wrap_key(Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arrow)>,
        Pair.LinkPair<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v)>,
        Interpret.rel_key(U,s_v,t_v,ambient_vertex(U,arrow)))>:
  match arrow:
    case Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k}:
      match bar:
        case ((bsl,btl),(bel,ber)):
          +arr: Arrow.Code<U> = Arrow.Code{s0,t0,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k}
          +q1: Raw.Code<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),Vertex.Box<H>> =
            cast_span(U,arr,s_v,t_v,src_eq,tgt_eq)
          +q2: Raw.Code<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
            Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arr)>>> =
            Arrow.wrap_span(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
              Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arr)>,
              Interpret.rel_span(U,s_v,t_v,ambient_vertex(U,arr)))
          +rc: Iso.Code<Vertex.Box<H>,Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arr)>>> =
            unit_rel_code(Vertex.Box<H>,Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arr)>>)
          resp1: Key.Respect(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
              Vertex.Box<H>,Vertex.Box<I>,q1,Arrow.wrap_key(H,I,k)) =
            cast_span_respect(U,arr,s_v,t_v,src_eq,tgt_eq,av1)
          sv_cast: Unary.SetValued(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
              Vertex.Box<H>,Vertex.Box<I>,q1,Arrow.wrap_key(H,I,k)) =
            cast_span_set_valued(U,arr,s_v,t_v,src_eq,tgt_eq,av2,av3,sv)
          BatchedIso.Iso{
            rc,
            len => xs =>
              batch_forth_step1(U,s0,t0,s_v,t_v,H,I,fs,ft,k,src_eq,tgt_eq,bel,ber,len,xs,bsl(len,xs),btl(len,xs)),
            len => ys =>
              (batch_back_extract_links(U,s0,t0,s_v,t_v,H,I,fs,ft,k,len,ys),
               batch_back_assemble(U,s0,t0,s_v,t_v,H,I,fs,ft,k,src_eq,tgt_eq,len,ys,
                 binj_s(len,
                   batch_back_cast_lefts(U,s0,t0,s_v,t_v,H,I,fs,ft,k,src_eq,len,ys),
                   batch_back_target_lefts(U,s0,t0,s_v,t_v,H,I,fs,ft,k,len,ys),
                   batch_back_left_amb_eq(U,s0,t0,s_v,t_v,H,I,fs,ft,k,src_eq,len,ys)),
                 binj_t(len,
                   batch_back_cast_rights(U,s0,t0,s_v,t_v,H,I,fs,ft,k,tgt_eq,len,ys),
                   batch_back_target_rights(U,s0,t0,s_v,t_v,H,I,fs,ft,k,len,ys),
                   batch_back_right_amb_eq(U,s0,t0,s_v,t_v,H,I,fs,ft,k,tgt_eq,len,ys)))),
            x1 => x2 => y1 => y2 => same => rel1 => rel2 =>
              rlink_key_of_ends(U,s_v,t_v,ambient_vertex(U,arr),y1,y2,
                Ends.ends_trans(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
                  Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arr)>>,
                  Vertex.Box<H>,
                  Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arr)>>,
                  q2,q1,q2,y1,x1,y2,
                  Ends.ends_sym(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
                    Vertex.Box<H>,Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arr)>>,
                    q1,q2,x1,y1,Iso.endpoints(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
                      Vertex.Box<H>,Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arr)>>,
                      q1,q2,rc,x1,y1,rel1)),
                  Ends.ends_trans(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
                    Vertex.Box<H>,Vertex.Box<H>,
                    Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arr)>>,
                    q1,q1,q2,x1,x2,y2,
                    resp1(x1,x2,same),
                    Iso.endpoints(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
                      Vertex.Box<H>,Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arr)>>,
                      q1,q2,rc,x2,y2,rel2)))),
            x1 => x2 => y1 => y2 => same => rel1 => rel2 =>
              sv_cast(x1,x2,
                IsoUnary.pull_ends(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
                  Vertex.Box<H>,Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arr)>>,
                  q1,q2,x1,x2,y1,y2,
                  Interpret.rel_wrap_respect(U,s_v,t_v,ambient_vertex(U,arr))(y1,y2,same),
                  Iso.endpoints(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
                    Vertex.Box<H>,Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arr)>>,
                    q1,q2,rc,x1,y1,rel1),
                  Iso.endpoints(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
                    Vertex.Box<H>,Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,ambient_vertex(U,arr)>>,
                    q1,q2,rc,x2,y2,rel2)))
          }

# ============================================================================
# Section 4: SpanModel Normalization, Role Isomorphisms & normalize_satisfies
# ============================================================================

def nat_add(+a: Nat, +b: Nat) -> Nat:
  match a:
    case 0n: b
    case 1n+p: (1n + nat_add(p,b) : Nat)

def nat_mul(+a: Nat, +b: Nat) -> Nat:
  match a:
    case 0n: 0n
    case 1n+p: nat_add(b,nat_mul(p,b))

def with_pair_type(-A: Type, -B: Type, -R: Type, p: A & B, k: A -> B -> R) -> R:
  match p:
    case (a,b): k(a,b)

def split_copies_step(-T: Type, -p: Nat, -b: Nat,
    x: T, pair: Structural.Copies(p,T) & Structural.Copies(b,T)) ->
    (Structural.Copies(1n+p,T) & Structural.Copies(b,T)):
  match pair:
    case (left,right): ((x,left),right)

def split_copies(+a: Nat, +b: Nat, -T: Type,
    xs: Structural.Copies(nat_add(a,b),T)) ->
    (Structural.Copies(a,T) & Structural.Copies(b,T)):
  match a:
    case 0n: (Unit{},xs)
    case 1n+p:
      match xs:
        case (x,rest):
          split_copies_step(T,p,b,x,split_copies(p,b,T,rest))

def with_split_copies(+a: Nat, +b: Nat, -T: Type, -R: Type,
    xs: Structural.Copies(nat_add(a,b),T),
    k: Structural.Copies(a,T) -> Structural.Copies(b,T) -> R) -> R:
  with_pair_type(Structural.Copies(a,T),Structural.Copies(b,T),R,split_copies(a,b,T,xs),k)

def enabled_unique(+flag: Bool, +x: Slots.Enabled(flag), +y: Slots.Enabled(flag)) ->
    {x == y : Slots.Enabled(flag)}:
  match flag:
    case False{}: Index.absurd({x == y : Empty},x)
    case True{}:
      match x y:
        case Unit{} Unit{}: {==}

def head_is_ordinary(+k: Syntax.DeclKind) ->
    {LocalId.is_ordinary(ShapeRoles.mode(k,ShapeRoles.HeadArrow{})) == True{} : Bool}:
  match k:
    case Syntax.Basic{}: {==}
    case Syntax.ReferenceSet{}: {==}
    case Syntax.ReferenceBag{}: {==}

def deref_is_ordinary(+k: Syntax.DeclKind) ->
    {LocalId.is_ordinary(ShapeRoles.mode(k,ShapeRoles.DereferenceArrow{})) == True{} : Bool}:
  match k:
    case Syntax.Basic{}: {==}
    case Syntax.ReferenceSet{}: {==}
    case Syntax.ReferenceBag{}: {==}

def GraphVertexAt(-V: Data, -E: Data, -W: Data, -F: Data,
    g: Graph.Code<V,E,W,F>, -v: V, -w: W) -> Data:
  match g:
    case Graph.Code{Fn.Code{fv},fe}:
      {fv(v) == w : W}

def GraphEdgeAt(-V: Data, -E: Data, -W: Data, -F: Data,
    g: Graph.Code<V,E,W,F>, -e: E, -f: F) -> Data:
  match g:
    case Graph.Code{fv,Fn.Code{fe}}:
      {fe(e) == f : F}

def graph_vertex_to_fn_at(-V: Data, -E: Data, -W: Data, -F: Data,
    +g: Graph.Code<V,E,W,F>, -v: V, -w: W,
    +eq: GraphVertexAt(V,E,W,F,g,v,w)) ->
    Fn.At(V,W,Graph.vertex_code(V,E,W,F,g),v,w):
  match g:
    case Graph.Code{Fn.Code{fv},fe}:
      Equal.sym(W,fv(v),w,eq)

def graph_edge_to_fn_at(-V: Data, -E: Data, -W: Data, -F: Data,
    +g: Graph.Code<V,E,W,F>, -e: E, -f: F,
    +eq: GraphEdgeAt(V,E,W,F,g,e,f)) ->
    Fn.At(E,F,Graph.edge_code(V,E,W,F,g),e,f):
  match g:
    case Graph.Code{fv,Fn.Code{fe}}:
      Equal.sym(F,fe(e),f,eq)

def gva_with_eq(-V: Data, -E: Data, -W: Data, -F: Data,
    +g: Graph.Code<V,E,W,F>, -v: V, +w1: W, +w2: W,
    +gva: GraphVertexAt(V,E,W,F,g,v,w1), +ew: {w1 == w2 : W}) ->
    GraphVertexAt(V,E,W,F,g,v,w2):
  match g:
    case Graph.Code{Fn.Code{fv},fe}:
      Equal.trans(W,fv(v),w1,w2,gva,ew)

def compose_unary_edge_at(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +u_map: Graph.Code<Arity.Unary,Unit,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>>,
    +mid: FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
    +arr: Arrow.Code<U>,
    +umid: GraphEdgeAt(Arity.Unary,Unit,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,u_map,Unit{},mid),
    +garr: GraphEdgeAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,g,mid,arr)) ->
    Fn.At(Unit,Arrow.Code<U>,
      Graph.edge_code(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,
        Graph.compose(Arity.Unary,Unit,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
          Vertex.Code<U>,Arrow.Code<U>,u_map,g)),
      Unit{},arr):
  match g u_map:
    case Graph.Code{gv,Fn.Code{ge}} Graph.Code{uv,Fn.Code{ue}}:
      Equal.sym(Arrow.Code<U>,ge(ue(Unit{})),arr,
        Equal.trans(Arrow.Code<U>,ge(ue(Unit{})),ge(mid),arr,
          Equal.cong(FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Arrow.Code<U>,ge,ue(Unit{}),mid,umid),
          garr))

type ModelTable<-n: Nat, -U: Data> is Data:
  ModelTable{
    +heads: Finite.Vec(Vertex.Code<U>,n),
    +head_arrows: Finite.Vec(Arrow.Code<U>,n),
    +parent_arrows: Finite.Vec(Arrow.Code<U>,n),
    +deref_arrows: Finite.Vec(Arrow.Code<U>,n),
    +target_arrows: Finite.Vec(Arrow.Code<U>,n),
    +inclusion_arrows: Finite.Vec(Arrow.Code<U>,n)
  }

def tab_head(+n: Nat, -U: Data, +tab: ModelTable<n,U>, +d: Index.At(n)) -> Vertex.Code<U>:
  match tab:
    case ModelTable{hs,ha,pa,da,ta,ia}: Finite.get(Vertex.Code<U>,n,hs,d)

def tab_head_arrow(+n: Nat, -U: Data, +tab: ModelTable<n,U>, +d: Index.At(n)) -> Arrow.Code<U>:
  match tab:
    case ModelTable{hs,ha,pa,da,ta,ia}: Finite.get(Arrow.Code<U>,n,ha,d)

def tab_parent_arrow(+n: Nat, -U: Data, +tab: ModelTable<n,U>, +d: Index.At(n)) -> Arrow.Code<U>:
  match tab:
    case ModelTable{hs,ha,pa,da,ta,ia}: Finite.get(Arrow.Code<U>,n,pa,d)

def tab_deref_arrow(+n: Nat, -U: Data, +tab: ModelTable<n,U>, +d: Index.At(n)) -> Arrow.Code<U>:
  match tab:
    case ModelTable{hs,ha,pa,da,ta,ia}: Finite.get(Arrow.Code<U>,n,da,d)

def tab_target_arrow(+n: Nat, -U: Data, +tab: ModelTable<n,U>, +d: Index.At(n)) -> Arrow.Code<U>:
  match tab:
    case ModelTable{hs,ha,pa,da,ta,ia}: Finite.get(Arrow.Code<U>,n,ta,d)

def tab_inclusion_arrow(+n: Nat, -U: Data, +tab: ModelTable<n,U>, +d: Index.At(n)) -> Arrow.Code<U>:
  match tab:
    case ModelTable{hs,ha,pa,da,ta,ia}: Finite.get(Arrow.Code<U>,n,ia,d)

type HeadSlotAligned<-n: Nat, -U: Data, -m: Core.Core<n>,
    -g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    -tab: ModelTable<n,U>, -d: Index.At(n)> is Data:
  HeadSlotActive{
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool},
    +head_edge: GraphEdgeAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
      g,FamOcc.Ordinary{d,Family.MapBox{Slots.HeadMap{LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp)}}},
      tab_head_arrow(n,U,tab,d)),
    +head_src: {Arrow.source(U,tab_head_arrow(n,U,tab,d)) == tab_head(n,U,tab,Interpret.parent_or_self(n,m,d)) : Vertex.Code<U>},
    +head_tgt: {Arrow.target(U,tab_head_arrow(n,U,tab,d)) == tab_head(n,U,tab,d) : Vertex.Code<U>},
    +parent_edge: GraphEdgeAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
      g,FamOcc.Ordinary{d,Family.MapBox{Slots.ParentMap{LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp)}}},
      tab_parent_arrow(n,U,tab,d)),
    +parent_src: {Arrow.source(U,tab_parent_arrow(n,U,tab,d)) == tab_head(n,U,tab,d) : Vertex.Code<U>},
    +parent_tgt: {Arrow.target(U,tab_parent_arrow(n,U,tab,d)) == tab_head(n,U,tab,Interpret.parent_or_self(n,m,d)) : Vertex.Code<U>}
  }
  HeadSlotInactive{
    +hnp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == False{} : Bool},
    +head_empty: {tab_head_arrow(n,U,tab,d) ==
      empty_arrow(U,tab_head(n,U,tab,Interpret.parent_or_self(n,m,d)),tab_head(n,U,tab,d)) : Arrow.Code<U>}
  }

type DerefSlotAligned<-n: Nat, -U: Data, -m: Core.Core<n>,
    -g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    -tab: ModelTable<n,U>, -d: Index.At(n)> is Data:
  DerefSlotActive{
    +hr: {ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))) == True{} : Bool},
    +deref_edge: GraphEdgeAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
      g,FamOcc.Ordinary{d,Family.MapBox{Slots.DereferenceMap{LocalId.to_enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),hr)}}},
      tab_deref_arrow(n,U,tab,d)),
    +deref_src: {Arrow.source(U,tab_deref_arrow(n,U,tab,d)) == tab_head(n,U,tab,d) : Vertex.Code<U>},
    +deref_tgt: {Arrow.target(U,tab_deref_arrow(n,U,tab,d)) == tab_head(n,U,tab,Interpret.target_or_self(n,m,d)) : Vertex.Code<U>}
  }
  DerefSlotInactive{
    +hnr: {ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))) == False{} : Bool},
    +deref_empty: {tab_deref_arrow(n,U,tab,d) ==
      empty_arrow(U,tab_head(n,U,tab,d),tab_head(n,U,tab,Interpret.target_or_self(n,m,d))) : Arrow.Code<U>}
  }

type TargetSlotAligned<-n: Nat, -U: Data, -m: Core.Core<n>,
    -g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    -tab: ModelTable<n,U>, -d: Index.At(n)> is Data:
  TargetSlotActive{
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool},
    +hr: {ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))) == True{} : Bool},
    +target_edge: GraphEdgeAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
      g,FamOcc.Ordinary{d,Family.MapBox{Slots.TargetMap{
        LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp),
        LocalId.to_enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),hr)}}},
      tab_target_arrow(n,U,tab,d)),
    +target_src: {Arrow.source(U,tab_target_arrow(n,U,tab,d)) == tab_head(n,U,tab,Interpret.parent_or_self(n,m,d)) : Vertex.Code<U>},
    +target_tgt: {Arrow.target(U,tab_target_arrow(n,U,tab,d)) == tab_head(n,U,tab,Interpret.target_or_self(n,m,d)) : Vertex.Code<U>}
  }
  TargetSlotNoParent{
    +hnp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == False{} : Bool}
  }
  TargetSlotNoRef{
    +hnr: {ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))) == False{} : Bool}
  }

type InclSlotAligned<-n: Nat, -U: Data, -m: Core.Core<n>,
    -g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    -tab: ModelTable<n,U>, -d: Index.At(n)> is Data:
  InclSlotActive{
    +super_decl: Index.At(n),
    +hsup: {Core.row_super(n,m,d) == Some{super_decl} : Maybe<&2,Index.At(n)>},
    +incl_edge: GraphEdgeAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
      g,FamOcc.Inclusion{d,FamOcc.SelectedBox{Bridge.make_head_selected_opt(n,m,d,super_decl,Core.row_super(n,m,d),hsup)}},
      tab_inclusion_arrow(n,U,tab,d)),
    +incl_src: {Arrow.source(U,tab_inclusion_arrow(n,U,tab,d)) == tab_head(n,U,tab,d) : Vertex.Code<U>},
    +incl_tgt: {Arrow.target(U,tab_inclusion_arrow(n,U,tab,d)) == tab_head(n,U,tab,super_decl) : Vertex.Code<U>}
  }
  InclSlotInactive{
    +hnone: {Core.row_super(n,m,d) == None{} : Maybe<&2,Index.At(n)>}
  }

type SlotAligned<-n: Nat, -U: Data, -m: Core.Core<n>,
    -g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    -tab: ModelTable<n,U>, -d: Index.At(n)> is Data:
  SlotAligned{
    +vertex_at: GraphVertexAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
      g,d,tab_head(n,U,tab,d)),
    +head_slot: HeadSlotAligned<n,U,m,g,tab,d>,
    +deref_slot: DerefSlotAligned<n,U,m,g,tab,d>,
    +target_slot: TargetSlotAligned<n,U,m,g,tab,d>,
    +incl_slot: InclSlotAligned<n,U,m,g,tab,d>
  }

def SlotAlignedVec(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>,
    k: Nat, ds: Finite.Vec(Index.At(n),k)) -> Data:
  match k:
    case 0n: Unit
    case 1n+p:
      match ds:
        case Finite.Cell{d,dt}:
          Finite.Cell<SlotAligned<n,U,m,g,tab,d>,SlotAlignedVec(n,U,m,g,tab,p,dt)>

def TableAligned(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>) -> Data:
  SlotAlignedVec(n,U,m,g,tab,n,Core.indices_vec(n))

def slot_aligned_vec_get(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>,
    +k: Nat, +ds: Finite.Vec(Index.At(n),k),
    +sv: SlotAlignedVec(n,U,m,g,tab,k,ds), +i: Index.At(k)) ->
    SlotAligned<n,U,m,g,tab,Finite.get(Index.At(n),k,ds,i)>:
  match k:
    case 0n:
      Index.absurd(SlotAligned<n,U,m,g,tab,Finite.get(Index.At(n),0n,ds,i)>,i)
    case 1n+p:
      match ds:
        case Finite.Cell{d,dt}:
          match sv:
            case Finite.Cell{sd,sdt}:
              match i:
                case Index.ZeroIndex{}: sd
                case Index.NextIndex{j}: slot_aligned_vec_get(n,U,m,g,tab,p,dt,sdt,j)

def cast_slot_aligned(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>,
    -d1: Index.At(n), -d2: Index.At(n),
    eq: {d1 == d2 : Index.At(n)},
    sa: SlotAligned<n,U,m,g,tab,d1>) -> SlotAligned<n,U,m,g,tab,d2>:
  %eq : SlotAligned<n,U,m,g,tab,_>
  sa

def table_aligned_at(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>,
    +aligned: TableAligned(n,U,m,g,tab), +d: Index.At(n)) ->
    SlotAligned<n,U,m,g,tab,d>:
  cast_slot_aligned(n,U,m,g,tab,
    Finite.get(Index.At(n),n,Core.indices_vec(n),d),d,
    Core.get_indices_vec(n,d),
    slot_aligned_vec_get(n,U,m,g,tab,n,Core.indices_vec(n),aligned,d))

def slot_vertex_at(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +d: Index.At(n),
    +sa: SlotAligned<n,U,m,g,tab,d>) ->
    GraphVertexAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
      g,d,tab_head(n,U,tab,d)):
  match sa:
    case SlotAligned{va,hs,ds,ts,insa}: va

def slot_head(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +d: Index.At(n),
    +sa: SlotAligned<n,U,m,g,tab,d>) ->
    HeadSlotAligned<n,U,m,g,tab,d>:
  match sa:
    case SlotAligned{va,hs,ds,ts,insa}: hs

def slot_deref(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +d: Index.At(n),
    +sa: SlotAligned<n,U,m,g,tab,d>) ->
    DerefSlotAligned<n,U,m,g,tab,d>:
  match sa:
    case SlotAligned{va,hs,ds,ts,insa}: ds

def slot_target(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +d: Index.At(n),
    +sa: SlotAligned<n,U,m,g,tab,d>) ->
    TargetSlotAligned<n,U,m,g,tab,d>:
  match sa:
    case SlotAligned{va,hs,ds,ts,insa}: ts

def slot_incl(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +d: Index.At(n),
    +sa: SlotAligned<n,U,m,g,tab,d>) ->
    InclSlotAligned<n,U,m,g,tab,d>:
  match sa:
    case SlotAligned{va,hs,ds,ts,insa}: insa

# Extracting aligned edge & endpoint equalities for active guards.
def active_head_edge(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +d: Index.At(n),
    +hsa: HeadSlotAligned<n,U,m,g,tab,d>,
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool}) ->
    GraphEdgeAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
      g,FamOcc.Ordinary{d,Family.MapBox{Slots.HeadMap{LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp)}}},
      tab_head_arrow(n,U,tab,d)):
  match hsa:
    case HeadSlotActive{hp0,he,hsrc,htgt,pe,psrc,ptgt}:
      +een: {LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp0) ==
             LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp) :
             Slots.Enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)))} =
        enabled_unique(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),
          LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp0),
          LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp))
      %een : GraphEdgeAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
        g,FamOcc.Ordinary{d,Family.MapBox{Slots.HeadMap{_}}},tab_head_arrow(n,U,tab,d))
      he
    case HeadSlotInactive{hnp,hemp}:
      Index.absurd(
        GraphEdgeAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
          g,FamOcc.Ordinary{d,Family.MapBox{Slots.HeadMap{LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp)}}},
          tab_head_arrow(n,U,tab,d)),
        Logic.false_true(Equal.trans(Bool,False{},FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),True{},
          Equal.sym(Bool,FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),False{},hnp),hp)))

def any_head_src(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +d: Index.At(n),
    +hsa: HeadSlotAligned<n,U,m,g,tab,d>) ->
    {Arrow.source(U,tab_head_arrow(n,U,tab,d)) == tab_head(n,U,tab,Interpret.parent_or_self(n,m,d)) : Vertex.Code<U>}:
  match hsa:
    case HeadSlotActive{hp0,he,hsrc,htgt,pe,psrc,ptgt}: hsrc
    case HeadSlotInactive{hnp,hemp}:
      Equal.cong(Arrow.Code<U>,Vertex.Code<U>,Arrow.source(U),
        tab_head_arrow(n,U,tab,d),
        empty_arrow(U,tab_head(n,U,tab,Interpret.parent_or_self(n,m,d)),tab_head(n,U,tab,d)),
        hemp)

def any_head_tgt(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +d: Index.At(n),
    +hsa: HeadSlotAligned<n,U,m,g,tab,d>) ->
    {Arrow.target(U,tab_head_arrow(n,U,tab,d)) == tab_head(n,U,tab,d) : Vertex.Code<U>}:
  match hsa:
    case HeadSlotActive{hp0,he,hsrc,htgt,pe,psrc,ptgt}: htgt
    case HeadSlotInactive{hnp,hemp}:
      Equal.cong(Arrow.Code<U>,Vertex.Code<U>,Arrow.target(U),
        tab_head_arrow(n,U,tab,d),
        empty_arrow(U,tab_head(n,U,tab,Interpret.parent_or_self(n,m,d)),tab_head(n,U,tab,d)),
        hemp)

def active_parent_edge(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +d: Index.At(n),
    +hsa: HeadSlotAligned<n,U,m,g,tab,d>,
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool}) ->
    GraphEdgeAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
      g,FamOcc.Ordinary{d,Family.MapBox{Slots.ParentMap{LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp)}}},
      tab_parent_arrow(n,U,tab,d)):
  match hsa:
    case HeadSlotActive{hp0,he,hsrc,htgt,pe,psrc,ptgt}:
      +een: {LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp0) ==
             LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp) :
             Slots.Enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)))} =
        enabled_unique(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),
          LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp0),
          LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp))
      %een : GraphEdgeAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
        g,FamOcc.Ordinary{d,Family.MapBox{Slots.ParentMap{_}}},tab_parent_arrow(n,U,tab,d))
      pe
    case HeadSlotInactive{hnp,hemp}:
      Index.absurd(
        GraphEdgeAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
          g,FamOcc.Ordinary{d,Family.MapBox{Slots.ParentMap{LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp)}}},
          tab_parent_arrow(n,U,tab,d)),
        Logic.false_true(Equal.trans(Bool,False{},FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),True{},
          Equal.sym(Bool,FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),False{},hnp),hp)))

def active_parent_src(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +d: Index.At(n),
    +hsa: HeadSlotAligned<n,U,m,g,tab,d>,
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool}) ->
    {Arrow.source(U,tab_parent_arrow(n,U,tab,d)) == tab_head(n,U,tab,d) : Vertex.Code<U>}:
  match hsa:
    case HeadSlotActive{hp0,he,hsrc,htgt,pe,psrc,ptgt}: psrc
    case HeadSlotInactive{hnp,hemp}:
      Index.absurd({Arrow.source(U,tab_parent_arrow(n,U,tab,d)) == tab_head(n,U,tab,d) : Vertex.Code<U>},
        Logic.false_true(Equal.trans(Bool,False{},FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),True{},
          Equal.sym(Bool,FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),False{},hnp),hp)))

def active_parent_tgt(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +d: Index.At(n),
    +hsa: HeadSlotAligned<n,U,m,g,tab,d>,
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool}) ->
    {Arrow.target(U,tab_parent_arrow(n,U,tab,d)) == tab_head(n,U,tab,Interpret.parent_or_self(n,m,d)) : Vertex.Code<U>}:
  match hsa:
    case HeadSlotActive{hp0,he,hsrc,htgt,pe,psrc,ptgt}: ptgt
    case HeadSlotInactive{hnp,hemp}:
      Index.absurd({Arrow.target(U,tab_parent_arrow(n,U,tab,d)) == tab_head(n,U,tab,Interpret.parent_or_self(n,m,d)) : Vertex.Code<U>},
        Logic.false_true(Equal.trans(Bool,False{},FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),True{},
          Equal.sym(Bool,FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),False{},hnp),hp)))

def active_deref_edge_en(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +d: Index.At(n),
    +dsa: DerefSlotAligned<n,U,m,g,tab,d>,
    +en_r: Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))))) ->
    GraphEdgeAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
      g,FamOcc.Ordinary{d,Family.MapBox{Slots.DereferenceMap{en_r}}},
      tab_deref_arrow(n,U,tab,d)):
  match dsa:
    case DerefSlotActive{hr0,de,dsrc,dtgt}:
      +een: {LocalId.to_enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),hr0) == en_r :
             Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))))} =
        enabled_unique(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),
          LocalId.to_enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),hr0),en_r)
      %een : GraphEdgeAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
        g,FamOcc.Ordinary{d,Family.MapBox{Slots.DereferenceMap{_}}},tab_deref_arrow(n,U,tab,d))
      de
    case DerefSlotInactive{hnr,demp}:
      +hr: {ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))) == True{} : Bool} =
        LocalId.from_enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),en_r)
      Index.absurd(
        GraphEdgeAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
          g,FamOcc.Ordinary{d,Family.MapBox{Slots.DereferenceMap{en_r}}},
          tab_deref_arrow(n,U,tab,d)),
        Logic.false_true(Equal.trans(Bool,False{},ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),True{},
          Equal.sym(Bool,ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),False{},hnr),hr)))

def any_deref_src(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +d: Index.At(n),
    +dsa: DerefSlotAligned<n,U,m,g,tab,d>) ->
    {Arrow.source(U,tab_deref_arrow(n,U,tab,d)) == tab_head(n,U,tab,d) : Vertex.Code<U>}:
  match dsa:
    case DerefSlotActive{hr0,de,dsrc,dtgt}: dsrc
    case DerefSlotInactive{hnr,demp}:
      Equal.cong(Arrow.Code<U>,Vertex.Code<U>,Arrow.source(U),
        tab_deref_arrow(n,U,tab,d),
        empty_arrow(U,tab_head(n,U,tab,d),tab_head(n,U,tab,Interpret.target_or_self(n,m,d))),
        demp)

def any_deref_tgt(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +d: Index.At(n),
    +dsa: DerefSlotAligned<n,U,m,g,tab,d>) ->
    {Arrow.target(U,tab_deref_arrow(n,U,tab,d)) == tab_head(n,U,tab,Interpret.target_or_self(n,m,d)) : Vertex.Code<U>}:
  match dsa:
    case DerefSlotActive{hr0,de,dsrc,dtgt}: dtgt
    case DerefSlotInactive{hnr,demp}:
      Equal.cong(Arrow.Code<U>,Vertex.Code<U>,Arrow.target(U),
        tab_deref_arrow(n,U,tab,d),
        empty_arrow(U,tab_head(n,U,tab,d),tab_head(n,U,tab,Interpret.target_or_self(n,m,d))),
        demp)

def active_target_edge(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +d: Index.At(n),
    +tsa: TargetSlotAligned<n,U,m,g,tab,d>,
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool},
    +hr: {ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))) == True{} : Bool}) ->
    GraphEdgeAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
      g,FamOcc.Ordinary{d,Family.MapBox{Slots.TargetMap{
        LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp),
        LocalId.to_enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),hr)}}},
      tab_target_arrow(n,U,tab,d)):
  match tsa:
    case TargetSlotActive{hp0,hr0,te,tsrc,ttgt}:
      +ep: {LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp0) ==
            LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp) :
            Slots.Enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)))} =
        enabled_unique(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),
          LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp0),
          LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp))
      +er: {LocalId.to_enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),hr0) ==
            LocalId.to_enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),hr) :
            Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))))} =
        enabled_unique(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),
          LocalId.to_enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),hr0),
          LocalId.to_enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),hr))
      %ep : GraphEdgeAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
        g,FamOcc.Ordinary{d,Family.MapBox{Slots.TargetMap{_,
          LocalId.to_enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),hr)}}},
        tab_target_arrow(n,U,tab,d))
      %er : GraphEdgeAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
        g,FamOcc.Ordinary{d,Family.MapBox{Slots.TargetMap{
          LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp0),_}}},
        tab_target_arrow(n,U,tab,d))
      te
    case TargetSlotNoParent{hnp}:
      Index.absurd(
        GraphEdgeAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
          g,FamOcc.Ordinary{d,Family.MapBox{Slots.TargetMap{
            LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp),
            LocalId.to_enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),hr)}}},
          tab_target_arrow(n,U,tab,d)),
        Logic.false_true(Equal.trans(Bool,False{},FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),True{},
          Equal.sym(Bool,FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),False{},hnp),hp)))
    case TargetSlotNoRef{hnr}:
      Index.absurd(
        GraphEdgeAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
          g,FamOcc.Ordinary{d,Family.MapBox{Slots.TargetMap{
            LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp),
            LocalId.to_enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),hr)}}},
          tab_target_arrow(n,U,tab,d)),
        Logic.false_true(Equal.trans(Bool,False{},ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),True{},
          Equal.sym(Bool,ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),False{},hnr),hr)))

def active_target_src(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +d: Index.At(n),
    +tsa: TargetSlotAligned<n,U,m,g,tab,d>,
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool},
    +hr: {ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))) == True{} : Bool}) ->
    {Arrow.source(U,tab_target_arrow(n,U,tab,d)) == tab_head(n,U,tab,Interpret.parent_or_self(n,m,d)) : Vertex.Code<U>}:
  match tsa:
    case TargetSlotActive{hp0,hr0,te,tsrc,ttgt}: tsrc
    case TargetSlotNoParent{hnp}:
      Index.absurd({Arrow.source(U,tab_target_arrow(n,U,tab,d)) == tab_head(n,U,tab,Interpret.parent_or_self(n,m,d)) : Vertex.Code<U>},
        Logic.false_true(Equal.trans(Bool,False{},FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),True{},
          Equal.sym(Bool,FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),False{},hnp),hp)))
    case TargetSlotNoRef{hnr}:
      Index.absurd({Arrow.source(U,tab_target_arrow(n,U,tab,d)) == tab_head(n,U,tab,Interpret.parent_or_self(n,m,d)) : Vertex.Code<U>},
        Logic.false_true(Equal.trans(Bool,False{},ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),True{},
          Equal.sym(Bool,ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),False{},hnr),hr)))

def active_target_tgt(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +d: Index.At(n),
    +tsa: TargetSlotAligned<n,U,m,g,tab,d>,
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool},
    +hr: {ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))) == True{} : Bool}) ->
    {Arrow.target(U,tab_target_arrow(n,U,tab,d)) == tab_head(n,U,tab,Interpret.target_or_self(n,m,d)) : Vertex.Code<U>}:
  match tsa:
    case TargetSlotActive{hp0,hr0,te,tsrc,ttgt}: ttgt
    case TargetSlotNoParent{hnp}:
      Index.absurd({Arrow.target(U,tab_target_arrow(n,U,tab,d)) == tab_head(n,U,tab,Interpret.target_or_self(n,m,d)) : Vertex.Code<U>},
        Logic.false_true(Equal.trans(Bool,False{},FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),True{},
          Equal.sym(Bool,FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),False{},hnp),hp)))
    case TargetSlotNoRef{hnr}:
      Index.absurd({Arrow.target(U,tab_target_arrow(n,U,tab,d)) == tab_head(n,U,tab,Interpret.target_or_self(n,m,d)) : Vertex.Code<U>},
        Logic.false_true(Equal.trans(Bool,False{},ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),True{},
          Equal.sym(Bool,ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),False{},hnr),hr)))

def head_selected_opt_unique(+n: Nat, +m: Core.Core<n>, +d: Index.At(n),
    +e0: Index.At(n), +e: Index.At(n),
    +opt: Maybe<&2,Index.At(n)>,
    +he0: {opt == Some{e0} : Maybe<&2,Index.At(n)>},
    +he: {opt == Some{e} : Maybe<&2,Index.At(n)>}) ->
    {Bridge.make_head_selected_opt(n,m,d,e0,opt,he0) ==
     Bridge.make_head_selected_opt(n,m,d,e,opt,he) :
     FamOcc.Selected(Index.At(n),Core.row_fn(n,m),d,opt)}:
  match opt:
    case None{}:
      Index.absurd(
        {Bridge.make_head_selected_opt(n,m,d,e0,None{},he0) ==
         Bridge.make_head_selected_opt(n,m,d,e,None{},he) :
         FamOcc.Selected(Index.At(n),Core.row_fn(n,m),d,None{})},
        Bridge.none_some_empty(Index.At(n),e,he))
    case Some{u}: {==}

def active_incl_edge(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +d: Index.At(n), +e: Index.At(n),
    +isa: InclSlotAligned<n,U,m,g,tab,d>,
    +he: {Core.row_super(n,m,d) == Some{e} : Maybe<&2,Index.At(n)>}) ->
    GraphEdgeAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
      g,FamOcc.Inclusion{d,FamOcc.SelectedBox{Bridge.make_head_selected_opt(n,m,d,e,Core.row_super(n,m,d),he)}},
      tab_inclusion_arrow(n,U,tab,d)):
  match isa:
    case InclSlotActive{e0,he0,ie,isrc,itgt}:
      +esel: {Bridge.make_head_selected_opt(n,m,d,e0,Core.row_super(n,m,d),he0) ==
              Bridge.make_head_selected_opt(n,m,d,e,Core.row_super(n,m,d),he) :
              FamOcc.Selected(Index.At(n),Core.row_fn(n,m),d,Core.row_super(n,m,d))} =
        head_selected_opt_unique(n,m,d,e0,e,Core.row_super(n,m,d),he0,he)
      %esel : GraphEdgeAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
        g,FamOcc.Inclusion{d,FamOcc.SelectedBox{_}},tab_inclusion_arrow(n,U,tab,d))
      ie
    case InclSlotInactive{hnone}:
      Index.absurd(
        GraphEdgeAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
          g,FamOcc.Inclusion{d,FamOcc.SelectedBox{Bridge.make_head_selected_opt(n,m,d,e,Core.row_super(n,m,d),he)}},
          tab_inclusion_arrow(n,U,tab,d)),
        Bridge.none_some_empty(Index.At(n),e,
          Equal.trans(Maybe<&2,Index.At(n)>,None{},Core.row_super(n,m,d),Some{e},
            Equal.sym(Maybe<&2,Index.At(n)>,Core.row_super(n,m,d),None{},hnone),he)))

def active_incl_src(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +d: Index.At(n), +e: Index.At(n),
    +isa: InclSlotAligned<n,U,m,g,tab,d>,
    +he: {Core.row_super(n,m,d) == Some{e} : Maybe<&2,Index.At(n)>}) ->
    {Arrow.source(U,tab_inclusion_arrow(n,U,tab,d)) == tab_head(n,U,tab,d) : Vertex.Code<U>}:
  match isa:
    case InclSlotActive{e0,he0,ie,isrc,itgt}: isrc
    case InclSlotInactive{hnone}:
      Index.absurd({Arrow.source(U,tab_inclusion_arrow(n,U,tab,d)) == tab_head(n,U,tab,d) : Vertex.Code<U>},
        Bridge.none_some_empty(Index.At(n),e,
          Equal.trans(Maybe<&2,Index.At(n)>,None{},Core.row_super(n,m,d),Some{e},
            Equal.sym(Maybe<&2,Index.At(n)>,Core.row_super(n,m,d),None{},hnone),he)))

def active_incl_tgt(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +d: Index.At(n), +e: Index.At(n),
    +isa: InclSlotAligned<n,U,m,g,tab,d>,
    +he: {Core.row_super(n,m,d) == Some{e} : Maybe<&2,Index.At(n)>}) ->
    {Arrow.target(U,tab_inclusion_arrow(n,U,tab,d)) == tab_head(n,U,tab,e) : Vertex.Code<U>}:
  match isa:
    case InclSlotActive{e0,he0,ie,isrc,itgt}:
      +ee: {e0 == e : Index.At(n)} =
        Equal.cong(Maybe<&2,Index.At(n)>,Index.At(n),o => FamilyRef.get(Index.At(n),o,d),
          Some{e0},Some{e},
          Equal.trans(Maybe<&2,Index.At(n)>,Some{e0},Core.row_super(n,m,d),Some{e},
            Equal.sym(Maybe<&2,Index.At(n)>,Core.row_super(n,m,d),Some{e0},he0),he))
      Equal.trans(Vertex.Code<U>,Arrow.target(U,tab_inclusion_arrow(n,U,tab,d)),
        tab_head(n,U,tab,e0),tab_head(n,U,tab,e),itgt,
        Equal.cong(Index.At(n),Vertex.Code<U>,x => tab_head(n,U,tab,x),e0,e,ee))
    case InclSlotInactive{hnone}:
      Index.absurd({Arrow.target(U,tab_inclusion_arrow(n,U,tab,d)) == tab_head(n,U,tab,e) : Vertex.Code<U>},
        Bridge.none_some_empty(Index.At(n),e,
          Equal.trans(Maybe<&2,Index.At(n)>,None{},Core.row_super(n,m,d),Some{e},
            Equal.sym(Maybe<&2,Index.At(n)>,Core.row_super(n,m,d),None{},hnone),he)))

# Normalized relational configuration (Normalization.lean: SpanModel.normalize).
def ambient_vec(-U: Data, +k: Nat, +arrows: Finite.Vec(Arrow.Code<U>,k)) ->
    Finite.Vec(Vertex.Code<Pair.LinkPair<U,U>>,k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match arrows:
        case Finite.Cell{arr,rest}:
          Finite.Cell{ambient_vertex(U,arr),ambient_vec(U,p,rest)}

def get_ambient_vec(-U: Data, +k: Nat, +arrows: Finite.Vec(Arrow.Code<U>,k), +i: Index.At(k)) ->
    {Finite.get(Vertex.Code<Pair.LinkPair<U,U>>,k,ambient_vec(U,k,arrows),i) ==
     ambient_vertex(U,Finite.get(Arrow.Code<U>,k,arrows,i)) : Vertex.Code<Pair.LinkPair<U,U>>}:
  match k:
    case 0n:
      Index.absurd({Finite.get(Vertex.Code<Pair.LinkPair<U,U>>,0n,ambient_vec(U,0n,arrows),i) ==
                    ambient_vertex(U,Finite.get(Arrow.Code<U>,0n,arrows,i)) : Vertex.Code<Pair.LinkPair<U,U>>},i)
    case 1n+p:
      match arrows:
        case Finite.Cell{arr,rest}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_ambient_vec(U,p,rest,j)

# [impl->req~clafer-structural-satisfaction~1]
def normalize_code(+n: Nat, -U: Data, +tab: ModelTable<n,U>, +root: U) ->
    Structural.Configuration<n,U>:
  match tab:
    case ModelTable{heads,ha,pa,da,ta,ia}:
      Structural.Configuration{
        root,
        heads,
        ambient_vec(U,n,ha),
        ambient_vec(U,n,da)
      }

def normalize_head_eq(+n: Nat, -U: Data, +tab: ModelTable<n,U>, +root: U, +d: Index.At(n)) ->
    {Structural.head_at(n,U,normalize_code(n,U,tab,root),d) == tab_head(n,U,tab,d) : Vertex.Code<U>}:
  match tab:
    case ModelTable{heads,ha,pa,da,ta,ia}: {==}

def normalize_contains_eq(+n: Nat, -U: Data, +tab: ModelTable<n,U>, +root: U, +d: Index.At(n)) ->
    {Structural.contains_at(n,U,normalize_code(n,U,tab,root),d) ==
     ambient_vertex(U,tab_head_arrow(n,U,tab,d)) : Vertex.Code<Pair.LinkPair<U,U>>}:
  match tab:
    case ModelTable{heads,ha,pa,da,ta,ia}:
      get_ambient_vec(U,n,ha,d)

def normalize_deref_eq(+n: Nat, -U: Data, +tab: ModelTable<n,U>, +root: U, +d: Index.At(n)) ->
    {Structural.deref_at(n,U,normalize_code(n,U,tab,root),d) ==
     ambient_vertex(U,tab_deref_arrow(n,U,tab,d)) : Vertex.Code<Pair.LinkPair<U,U>>}:
  match tab:
    case ModelTable{heads,ha,pa,da,ta,ia}:
      get_ambient_vec(U,n,da,d)

def cast_head_carrier(-U: Data, -v1: Vertex.Code<U>, -v2: Vertex.Code<U>,
    ev: {v1 == v2 : Vertex.Code<U>},
    m: Vertex.Valid(U,v1)) -> Vertex.Valid(U,v2):
  %ev : Vertex.Valid(U,_)
  m

def cast_arrow_valid(-U: Data, -a1: Arrow.Code<U>, -a2: Arrow.Code<U>,
    ea: {a1 == a2 : Arrow.Code<U>},
    m: Arrow.Valid(U,a1)) -> Arrow.Valid(U,a2):
  %ea : Arrow.Valid(U,_)
  m

def cast_pair_rel_member(-U: Data,
    -r1: Vertex.Code<Pair.LinkPair<U,U>>, -r2: Vertex.Code<Pair.LinkPair<U,U>>,
    -p: Pair.LinkPair<U,U>,
    er: {r1 == r2 : Vertex.Code<Pair.LinkPair<U,U>>},
    mem: Structural.Member<Pair.LinkPair<U,U>,r1,p>) ->
    Structural.Member<Pair.LinkPair<U,U>,r2,p>:
  %er : Structural.Member<Pair.LinkPair<U,U>,_,p>
  mem

def cast_head_member(-U: Data, -v1: Vertex.Code<U>, -v2: Vertex.Code<U>, -u: U,
    ev: {v1 == v2 : Vertex.Code<U>},
    mem: Structural.Member<U,v1,u>) -> Structural.Member<U,v2,u>:
  %ev : Structural.Member<U,_,u>
  mem

def NormAdm(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  Binding.Admission(U,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,g)

def tab_vertex_valid_step(-U: Data, -V: Data, -E: Data,
    +g: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>, -d: V, +target: Vertex.Code<U>,
    +gva: GraphVertexAt(V,E,Vertex.Code<U>,Arrow.Code<U>,g,d,target),
    vat: Binding.VertexAt(U,V,Graph.vertex_code(V,E,Vertex.Code<U>,Arrow.Code<U>,g),d)) ->
    Vertex.Valid(U,target):
  match g:
    case Graph.Code{Fn.Code{fv},fe}:
      match vat:
        case (+v,(same,vv)):
          cast_head_carrier(U,v,target,Equal.trans(Vertex.Code<U>,v,fv(d),target,same,gva),vv)

def tab_vertex_valid(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +aligned: TableAligned(n,U,m,g,tab),
    adm: NormAdm(n,U,m,g), +d: Index.At(n)) ->
    Vertex.Valid(U,tab_head(n,U,tab,d)):
  match adm:
    case (av,ae):
      tab_vertex_valid_step(U,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
        g,d,tab_head(n,U,tab,d),
        slot_vertex_at(n,U,m,g,tab,d,table_aligned_at(n,U,m,g,tab,aligned,d)),
        av(d))

def normalize_admitted(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    adm: NormAdm(n,U,m,g)) ->
    Structural.Admitted(n,U,normalize_code(n,U,tab,root)):
  d =>
    cast_head_carrier(U,tab_head(n,U,tab,d),
      Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
      Equal.sym(Vertex.Code<U>,Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
        tab_head(n,U,tab,d),normalize_head_eq(n,U,tab,root,d)),
      tab_vertex_valid(n,U,m,g,tab,aligned,adm,d))

def normalize_admitted_copies(+k: Nat, +n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    adms: Structural.Copies(k,NormAdm(n,U,m,g))) ->
    Structural.Copies(k,Structural.Admitted(n,U,normalize_code(n,U,tab,root))):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match adms:
        case (a1,rest):
          (normalize_admitted(n,U,m,g,tab,root,aligned,a1),
           normalize_admitted_copies(p,n,U,m,g,tab,root,aligned,rest))

def norm_vertex_valids_at(+k: Nat, +n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    +c: Index.At(n),
    adms: Structural.Copies(k,NormAdm(n,U,m,g))) ->
    Structural.Copies(k,Vertex.Valid(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),c))):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match adms:
        case (a1,rest):
          (normalize_admitted(n,U,m,g,tab,root,aligned,a1)(c),
           norm_vertex_valids_at(p,n,U,m,g,tab,root,aligned,c,rest))

def tab_edge_valid_step(-U: Data, -V: Data, -E: Data,
    +g: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>, -e: E, +target: Arrow.Code<U>,
    +gea: GraphEdgeAt(V,E,Vertex.Code<U>,Arrow.Code<U>,g,e,target),
    eat: Binding.ArrowAt(U,E,Graph.edge_code(V,E,Vertex.Code<U>,Arrow.Code<U>,g),e)) ->
    Arrow.Valid(U,target):
  match g:
    case Graph.Code{fv,Fn.Code{fe}}:
      match eat:
        case (+arr,(same,av)):
          cast_arrow_valid(U,arr,target,Equal.trans(Arrow.Code<U>,arr,fe(e),target,same,gea),av)

def empty_arrow_valid(-U: Data, +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>,
    vs: Vertex.Valid(U,s_v), vt: Vertex.Valid(U,t_v)) ->
    Arrow.Valid(U,empty_arrow(U,s_v,t_v)):
  ((vs,vt),empty_arrow_key_valid(U,s_v,t_v))

def tab_head_arrow_valid_dispatch(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +aligned: TableAligned(n,U,m,g,tab), +d: Index.At(n),
    +hsa: HeadSlotAligned<n,U,m,g,tab,d>,
    adm1: NormAdm(n,U,m,g), adm2: NormAdm(n,U,m,g)) ->
    Arrow.Valid(U,tab_head_arrow(n,U,tab,d)):
  match hsa:
    case HeadSlotActive{hp,he,hsrc,htgt,pe,psrc,ptgt}:
      match adm1:
        case (av,ae):
          tab_edge_valid_step(U,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
            g,FamOcc.Ordinary{d,Family.MapBox{Slots.HeadMap{LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp)}}},
            tab_head_arrow(n,U,tab,d),he,
            ae(FamOcc.Ordinary{d,Family.MapBox{Slots.HeadMap{LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp)}}}))
    case HeadSlotInactive{hnp,hemp}:
      +pos: Index.At(n) = Interpret.parent_or_self(n,m,d)
      cast_arrow_valid(U,
        empty_arrow(U,tab_head(n,U,tab,pos),tab_head(n,U,tab,d)),
        tab_head_arrow(n,U,tab,d),
        Equal.sym(Arrow.Code<U>,tab_head_arrow(n,U,tab,d),
          empty_arrow(U,tab_head(n,U,tab,pos),tab_head(n,U,tab,d)),hemp),
        empty_arrow_valid(U,tab_head(n,U,tab,pos),tab_head(n,U,tab,d),
          tab_vertex_valid(n,U,m,g,tab,aligned,adm1,pos),
          tab_vertex_valid(n,U,m,g,tab,aligned,adm2,d)))

def tab_head_arrow_valid(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +aligned: TableAligned(n,U,m,g,tab), +d: Index.At(n),
    adm1: NormAdm(n,U,m,g), adm2: NormAdm(n,U,m,g)) ->
    Arrow.Valid(U,tab_head_arrow(n,U,tab,d)):
  tab_head_arrow_valid_dispatch(n,U,m,g,tab,aligned,d,
    slot_head(n,U,m,g,tab,d,table_aligned_at(n,U,m,g,tab,aligned,d)),
    adm1,adm2)

def tab_head_arrow_valids(+k: Nat, +n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +aligned: TableAligned(n,U,m,g,tab), +d: Index.At(n),
    adms1: Structural.Copies(k,NormAdm(n,U,m,g)),
    adms2: Structural.Copies(k,NormAdm(n,U,m,g))) ->
    Structural.Copies(k,Arrow.Valid(U,tab_head_arrow(n,U,tab,d))):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match adms1:
        case (a1,r1):
          match adms2:
            case (a2,r2):
              (tab_head_arrow_valid(n,U,m,g,tab,aligned,d,a1,a2),
               tab_head_arrow_valids(p,n,U,m,g,tab,aligned,d,r1,r2))

def tab_deref_arrow_valid_dispatch(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +aligned: TableAligned(n,U,m,g,tab), +d: Index.At(n),
    +dsa: DerefSlotAligned<n,U,m,g,tab,d>,
    adm1: NormAdm(n,U,m,g), adm2: NormAdm(n,U,m,g)) ->
    Arrow.Valid(U,tab_deref_arrow(n,U,tab,d)):
  match dsa:
    case DerefSlotActive{hr,de,dsrc,dtgt}:
      match adm1:
        case (av,ae):
          tab_edge_valid_step(U,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
            g,FamOcc.Ordinary{d,Family.MapBox{Slots.DereferenceMap{LocalId.to_enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),hr)}}},
            tab_deref_arrow(n,U,tab,d),de,
            ae(FamOcc.Ordinary{d,Family.MapBox{Slots.DereferenceMap{LocalId.to_enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),hr)}}}))
    case DerefSlotInactive{hnr,demp}:
      +tos: Index.At(n) = Interpret.target_or_self(n,m,d)
      cast_arrow_valid(U,
        empty_arrow(U,tab_head(n,U,tab,d),tab_head(n,U,tab,tos)),
        tab_deref_arrow(n,U,tab,d),
        Equal.sym(Arrow.Code<U>,tab_deref_arrow(n,U,tab,d),
          empty_arrow(U,tab_head(n,U,tab,d),tab_head(n,U,tab,tos)),demp),
        empty_arrow_valid(U,tab_head(n,U,tab,d),tab_head(n,U,tab,tos),
          tab_vertex_valid(n,U,m,g,tab,aligned,adm1,d),
          tab_vertex_valid(n,U,m,g,tab,aligned,adm2,tos)))

def tab_deref_arrow_valid(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +aligned: TableAligned(n,U,m,g,tab), +d: Index.At(n),
    adm1: NormAdm(n,U,m,g), adm2: NormAdm(n,U,m,g)) ->
    Arrow.Valid(U,tab_deref_arrow(n,U,tab,d)):
  tab_deref_arrow_valid_dispatch(n,U,m,g,tab,aligned,d,
    slot_deref(n,U,m,g,tab,d,table_aligned_at(n,U,m,g,tab,aligned,d)),
    adm1,adm2)

def tab_deref_arrow_valids(+k: Nat, +n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +aligned: TableAligned(n,U,m,g,tab), +d: Index.At(n),
    adms1: Structural.Copies(k,NormAdm(n,U,m,g)),
    adms2: Structural.Copies(k,NormAdm(n,U,m,g))) ->
    Structural.Copies(k,Arrow.Valid(U,tab_deref_arrow(n,U,tab,d))):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match adms1:
        case (a1,r1):
          match adms2:
            case (a2,r2):
              (tab_deref_arrow_valid(n,U,m,g,tab,aligned,d,a1,a2),
               tab_deref_arrow_valids(p,n,U,m,g,tab,aligned,d,r1,r2))

def tab_parent_arrow_valid(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +aligned: TableAligned(n,U,m,g,tab), +d: Index.At(n),
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool},
    adm: NormAdm(n,U,m,g)) ->
    Arrow.Valid(U,tab_parent_arrow(n,U,tab,d)):
  match adm:
    case (av,ae):
      tab_edge_valid_step(U,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
        g,FamOcc.Ordinary{d,Family.MapBox{Slots.ParentMap{LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp)}}},
        tab_parent_arrow(n,U,tab,d),
        active_parent_edge(n,U,m,g,tab,d,slot_head(n,U,m,g,tab,d,table_aligned_at(n,U,m,g,tab,aligned,d)),hp),
        ae(FamOcc.Ordinary{d,Family.MapBox{Slots.ParentMap{LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp)}}}))

def tab_parent_arrow_valids(+k: Nat, +n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +aligned: TableAligned(n,U,m,g,tab), +d: Index.At(n),
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool},
    adms: Structural.Copies(k,NormAdm(n,U,m,g))) ->
    Structural.Copies(k,Arrow.Valid(U,tab_parent_arrow(n,U,tab,d))):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match adms:
        case (a1,rest):
          (tab_parent_arrow_valid(n,U,m,g,tab,aligned,d,hp,a1),
           tab_parent_arrow_valids(p,n,U,m,g,tab,aligned,d,hp,rest))

def tab_target_arrow_valid(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +aligned: TableAligned(n,U,m,g,tab), +d: Index.At(n),
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool},
    +hr: {ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))) == True{} : Bool},
    adm: NormAdm(n,U,m,g)) ->
    Arrow.Valid(U,tab_target_arrow(n,U,tab,d)):
  match adm:
    case (av,ae):
      +map: Family.MapBox<Index.At(n),Core.row_fn(n,m),d> =
        Family.MapBox{Slots.TargetMap{
          LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp),
          LocalId.to_enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),hr)}}
      tab_edge_valid_step(U,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
        g,FamOcc.Ordinary{d,map},
        tab_target_arrow(n,U,tab,d),
        active_target_edge(n,U,m,g,tab,d,slot_target(n,U,m,g,tab,d,table_aligned_at(n,U,m,g,tab,aligned,d)),hp,hr),
        ae(FamOcc.Ordinary{d,map}))

def tab_target_arrow_valids(+k: Nat, +n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +aligned: TableAligned(n,U,m,g,tab), +d: Index.At(n),
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool},
    +hr: {ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))) == True{} : Bool},
    adms: Structural.Copies(k,NormAdm(n,U,m,g))) ->
    Structural.Copies(k,Arrow.Valid(U,tab_target_arrow(n,U,tab,d))):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match adms:
        case (a1,rest):
          (tab_target_arrow_valid(n,U,m,g,tab,aligned,d,hp,hr,a1),
           tab_target_arrow_valids(p,n,U,m,g,tab,aligned,d,hp,hr,rest))

def tab_inclusion_arrow_valid(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +aligned: TableAligned(n,U,m,g,tab),
    +d: Index.At(n), +e: Index.At(n),
    +he: {Core.row_super(n,m,d) == Some{e} : Maybe<&2,Index.At(n)>},
    adm: NormAdm(n,U,m,g)) ->
    Arrow.Valid(U,tab_inclusion_arrow(n,U,tab,d)):
  match adm:
    case (av,ae):
      +sbox: FamOcc.SelectedBox<Index.At(n),Core.row_fn(n,m),d> =
        FamOcc.SelectedBox{Bridge.make_head_selected_opt(n,m,d,e,Core.row_super(n,m,d),he)}
      tab_edge_valid_step(U,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
        g,FamOcc.Inclusion{d,sbox},
        tab_inclusion_arrow(n,U,tab,d),
        active_incl_edge(n,U,m,g,tab,d,e,slot_incl(n,U,m,g,tab,d,table_aligned_at(n,U,m,g,tab,aligned,d)),he),
        ae(FamOcc.Inclusion{d,sbox}))

def ambient_vertex_cong(-U: Data, +a1: Arrow.Code<U>, +a2: Arrow.Code<U>,
    ea: {a1 == a2 : Arrow.Code<U>}) ->
    {ambient_vertex(U,a1) == ambient_vertex(U,a2) : Vertex.Code<Pair.LinkPair<U,U>>}:
  %ea : {ambient_vertex(U,a1) == ambient_vertex(U,_) : Vertex.Code<Pair.LinkPair<U,U>>}
  {==}

# Pure typedness & batch contains-head witnesses (zero affine inputs!).
def normalize_contains_typed_dispatch(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +d: Index.At(n),
    +hsa: HeadSlotAligned<n,U,m,g,tab,d>,
    +p: U, +x: U,
    +mem: Structural.Member<Pair.LinkPair<U,U>,ambient_vertex(U,tab_head_arrow(n,U,tab,d)),Pair.LinkPair{p,x}>) ->
    (Structural.InHead(n,U,normalize_code(n,U,tab,root),d,x) &
     (&c: Index.At(n) ->
       ({Core.row_parent(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>} &
        Structural.InHead(n,U,normalize_code(n,U,tab,root),c,p)))):
  match hsa:
    case HeadSlotActive{hp,he,hsrc,htgt,pe,psrc,ptgt}:
      +s: Structural.Configuration<n,U> = normalize_code(n,U,tab,root)
      +pos: Index.At(n) = Interpret.parent_or_self(n,m,d)
      +hx_tab: Structural.Member<U,tab_head(n,U,tab,d),x> =
        ambient_member_right_head(U,tab_head_arrow(n,U,tab,d),tab_head(n,U,tab,d),htgt,p,x,mem)
      +hp_tab: Structural.Member<U,tab_head(n,U,tab,pos),p> =
        ambient_member_left_head(U,tab_head_arrow(n,U,tab,d),tab_head(n,U,tab,pos),hsrc,p,x,mem)
      +hx: Structural.InHead(n,U,s,d,x) =
        cast_head_member(U,tab_head(n,U,tab,d),Structural.head_at(n,U,s,d),x,
          Equal.sym(Vertex.Code<U>,Structural.head_at(n,U,s,d),tab_head(n,U,tab,d),normalize_head_eq(n,U,tab,root,d)),
          hx_tab)
      +hp_pos: Structural.InHead(n,U,s,pos,p) =
        cast_head_member(U,tab_head(n,U,tab,pos),Structural.head_at(n,U,s,pos),p,
          Equal.sym(Vertex.Code<U>,Structural.head_at(n,U,s,pos),tab_head(n,U,tab,pos),normalize_head_eq(n,U,tab,root,pos)),
          hp_tab)
      (hx,(pos,(Bridge.parent_present(n,m,d,hp),hp_pos)))
    case HeadSlotInactive{hnp,hemp}:
      +s: Structural.Configuration<n,U> = normalize_code(n,U,tab,root)
      +pos: Index.At(n) = Interpret.parent_or_self(n,m,d)
      +mem_emp: Structural.Member<Pair.LinkPair<U,U>,
          ambient_vertex(U,empty_arrow(U,tab_head(n,U,tab,pos),tab_head(n,U,tab,d))),Pair.LinkPair{p,x}> =
        cast_pair_rel_member(U,
          ambient_vertex(U,tab_head_arrow(n,U,tab,d)),
          ambient_vertex(U,empty_arrow(U,tab_head(n,U,tab,pos),tab_head(n,U,tab,d))),
          Pair.LinkPair{p,x},
          ambient_vertex_cong(U,
            tab_head_arrow(n,U,tab,d),
            empty_arrow(U,tab_head(n,U,tab,pos),tab_head(n,U,tab,d)),hemp),
          mem)
      Index.absurd(
        Structural.InHead(n,U,s,d,x) &
          (&c: Index.At(n) -> ({Core.row_parent(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>} & Structural.InHead(n,U,s,c,p))),
        empty_ambient_absurd(U,tab_head(n,U,tab,pos),tab_head(n,U,tab,d),p,x,mem_emp))

def normalize_deref_typed_dispatch(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +d: Index.At(n),
    +dsa: DerefSlotAligned<n,U,m,g,tab,d>,
    +x: U, +t: U,
    +mem: Structural.Member<Pair.LinkPair<U,U>,ambient_vertex(U,tab_deref_arrow(n,U,tab,d)),Pair.LinkPair{x,t}>) ->
    (Structural.InHead(n,U,normalize_code(n,U,tab,root),d,x) &
     (&c: Index.At(n) ->
       ({Core.row_target(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>} &
        Structural.InHead(n,U,normalize_code(n,U,tab,root),c,t)))):
  match dsa:
    case DerefSlotActive{hr,de,dsrc,dtgt}:
      +s: Structural.Configuration<n,U> = normalize_code(n,U,tab,root)
      +tos: Index.At(n) = Interpret.target_or_self(n,m,d)
      +hx_tab: Structural.Member<U,tab_head(n,U,tab,d),x> =
        ambient_member_left_head(U,tab_deref_arrow(n,U,tab,d),tab_head(n,U,tab,d),dsrc,x,t,mem)
      +ht_tab: Structural.Member<U,tab_head(n,U,tab,tos),t> =
        ambient_member_right_head(U,tab_deref_arrow(n,U,tab,d),tab_head(n,U,tab,tos),dtgt,x,t,mem)
      +hx: Structural.InHead(n,U,s,d,x) =
        cast_head_member(U,tab_head(n,U,tab,d),Structural.head_at(n,U,s,d),x,
          Equal.sym(Vertex.Code<U>,Structural.head_at(n,U,s,d),tab_head(n,U,tab,d),normalize_head_eq(n,U,tab,root,d)),
          hx_tab)
      +ht_tos: Structural.InHead(n,U,s,tos,t) =
        cast_head_member(U,tab_head(n,U,tab,tos),Structural.head_at(n,U,s,tos),t,
          Equal.sym(Vertex.Code<U>,Structural.head_at(n,U,s,tos),tab_head(n,U,tab,tos),normalize_head_eq(n,U,tab,root,tos)),
          ht_tab)
      (hx,(tos,(Bridge.target_present(n,m,d,hr),ht_tos)))
    case DerefSlotInactive{hnr,demp}:
      +s: Structural.Configuration<n,U> = normalize_code(n,U,tab,root)
      +tos: Index.At(n) = Interpret.target_or_self(n,m,d)
      +mem_emp: Structural.Member<Pair.LinkPair<U,U>,
          ambient_vertex(U,empty_arrow(U,tab_head(n,U,tab,d),tab_head(n,U,tab,tos))),Pair.LinkPair{x,t}> =
        cast_pair_rel_member(U,
          ambient_vertex(U,tab_deref_arrow(n,U,tab,d)),
          ambient_vertex(U,empty_arrow(U,tab_head(n,U,tab,d),tab_head(n,U,tab,tos))),
          Pair.LinkPair{x,t},
          ambient_vertex_cong(U,
            tab_deref_arrow(n,U,tab,d),
            empty_arrow(U,tab_head(n,U,tab,d),tab_head(n,U,tab,tos)),demp),
          mem)
      Index.absurd(
        Structural.InHead(n,U,s,d,x) &
          (&c: Index.At(n) -> ({Core.row_target(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>} & Structural.InHead(n,U,s,c,t))),
        empty_ambient_absurd(U,tab_head(n,U,tab,d),tab_head(n,U,tab,tos),x,t,mem_emp))

# [proof->req~clafer-structural-satisfaction~1]
def normalize_typed(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab)) ->
    Structural.Typed(n,U,m,normalize_code(n,U,tab,root)):
  (d => p => x => hpx =>
     normalize_contains_typed_dispatch(n,U,m,g,tab,root,d,
       slot_head(n,U,m,g,tab,d,table_aligned_at(n,U,m,g,tab,aligned,d)),
       p,x,
       cast_pair_rel_member(U,
         Structural.contains_at(n,U,normalize_code(n,U,tab,root),d),
         ambient_vertex(U,tab_head_arrow(n,U,tab,d)),
         Pair.LinkPair{p,x},
         normalize_contains_eq(n,U,tab,root,d),hpx)),
   d => x => t => hxt =>
     normalize_deref_typed_dispatch(n,U,m,g,tab,root,d,
       slot_deref(n,U,m,g,tab,d,table_aligned_at(n,U,m,g,tab,aligned,d)),
       x,t,
       cast_pair_rel_member(U,
         Structural.deref_at(n,U,normalize_code(n,U,tab,root),d),
         ambient_vertex(U,tab_deref_arrow(n,U,tab,d)),
         Pair.LinkPair{x,t},
         normalize_deref_eq(n,U,tab,root,d),hxt)))

def normalize_cfib_in_head(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    +d: Index.At(n), +pu: U,
    +y: Structural.ContainsFiber<n,U,normalize_code(n,U,tab,root),d,pu>) ->
    Structural.InHead(n,U,normalize_code(n,U,tab,root),d,
      Structural.contains_fiber_obj(n,U,normalize_code(n,U,tab,root),d,pu,y)):
  match y:
    case Structural.ContainsFiber{xu,hpx}:
      with_pair_type(
        Structural.ContainsTyped(n,U,m,normalize_code(n,U,tab,root)),
        Structural.DerefTyped(n,U,m,normalize_code(n,U,tab,root)),
        Structural.InHead(n,U,normalize_code(n,U,tab,root),d,xu),
        normalize_typed(n,U,m,g,tab,root,aligned),
        ctyped => dtyped =>
          with_pair_type(
            Structural.InHead(n,U,normalize_code(n,U,tab,root),d,xu),
            &c: Index.At(n) -> ({Core.row_parent(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>} &
              Structural.InHead(n,U,normalize_code(n,U,tab,root),c,pu)),
            Structural.InHead(n,U,normalize_code(n,U,tab,root),d,xu),
            ctyped(d,pu,xu,hpx),
            hx => parent_part => hx))

def normalize_contains_heads_vec(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    +d: Index.At(n), +pu: U, +len: Nat,
    +ys: Finite.Vec(Structural.ContainsFiber<n,U,normalize_code(n,U,tab,root),d,pu>,len)) ->
    Interpret.ContainsHeadsVec(n,U,normalize_code(n,U,tab,root),d,pu,len,ys):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match ys:
        case Finite.Cell{y,yt}:
          Finite.Cell{
            normalize_cfib_in_head(n,U,m,g,tab,root,aligned,d,pu,y),
            normalize_contains_heads_vec(n,U,m,g,tab,root,aligned,d,pu,p,yt)
          }

def normalize_batch_contains_heads(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab)) ->
    Interpret.BatchContainsHeads(n,U,normalize_code(n,U,tab,root)):
  d => pu => len => ys =>
    normalize_contains_heads_vec(n,U,m,g,tab,root,aligned,d,pu,len,ys)

# Constructive slot vertex harvester from Graph.Valid at any declaration d.
type HarvestedSlot<-n: Nat, -U: Data, -m: Core.Core<n>,
    -g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    -d: Index.At(n)> is Data:
  HarvestedSlot{
    +vertex: Vertex.Code<U>,
    +vertex_at: GraphVertexAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,g,d,vertex)
  }

def harvest_vertex_finish(+n: Nat, -U: Data, +m: Core.Core<n>,
    -fv: Index.At(n) -> Vertex.Code<U>,
    -fe: FamOcc.MapId<Index.At(n),Core.core_family(n,m)> -> Arrow.Code<U>,
    +d: Index.At(n),
    res: &v: Vertex.Code<U> -> {v == fv(d) : Vertex.Code<U>}) ->
    HarvestedSlot<n,U,m,Graph.Code{Fn.Code{fv},Fn.Code{fe}},d>:
  match res:
    case (+v,hv):
      HarvestedSlot{v,Equal.sym(Vertex.Code<U>,v,fv(d),hv)}

def harvest_slot_vertex(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    gvalid: Graph.Valid(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
      LocalBank.graph(Index.At(n),Core.core_family(n,m)),Binding.shape(U),g),
    +d: Index.At(n)) -> HarvestedSlot<n,U,m,g,d>:
  match g:
    case Graph.Code{Fn.Code{fv},Fn.Code{fe}}:
      match gvalid:
        case (vev,eev):
          harvest_vertex_finish(n,U,m,fv,fe,d,vev(d))

# Reflecting SetValued, Multiplicity, Inclusion, Inverse, Commutation, and LiteralKey on g.
def g_holds_set_valued(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    model: Bridge.LocalIsModel(n,U,m,g),
    +d: Index.At(n), +map: Family.MapBox<Index.At(n),Core.row_fn(n,m),d>,
    +ord: LocalId.OrdinaryAt(Index.At(n),Core.core_family(n,m),d,map)) ->
    FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
      Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),
      g,Bridge.local_formula(n,m,LocalId.SetValued{d,map,ord})):
  Bridge.local_holds_at(n,U,m,g,model,LocalId.SetValued{d,map,ord})

def g_reflect_set_valued(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +d: Index.At(n), +map: Family.MapBox<Index.At(n),Core.row_fn(n,m),d>,
    +ord: LocalId.OrdinaryAt(Index.At(n),Core.core_family(n,m),d,map),
    +target: Arrow.Code<U>,
    +edge_at: GraphEdgeAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
      g,FamOcc.Ordinary{d,map},target),
    holds: FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
      Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),
      g,Bridge.local_formula(n,m,LocalId.SetValued{d,map,ord}))) ->
    Bridge.ArrowSetValued(U,target):
  Bridge.reflect_set_valued(U,
    Graph.compose(Arity.Unary,Unit,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      Vertex.Code<U>,Arrow.Code<U>,
      SchemaArrow.set_valued(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,
        Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Builtins.code(),
        LocalBank.role_graph(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m)),
        FamOcc.Ordinary{d,map}),
      g),
    target,
    compose_unary_edge_at(n,U,m,g,
      SchemaArrow.set_valued(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,
        Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Builtins.code(),
        LocalBank.role_graph(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m)),
        FamOcc.Ordinary{d,map}),
      FamOcc.Ordinary{d,map},target,{==},edge_at),
    holds)

def head_set_valued_dispatch(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +d: Index.At(n),
    +hsa: HeadSlotAligned<n,U,m,g,tab,d>,
    model: Bridge.LocalIsModel(n,U,m,g)) ->
    Bridge.ArrowSetValued(U,tab_head_arrow(n,U,tab,d)):
  match hsa:
    case HeadSlotActive{hp,he,hsrc,htgt,pe,psrc,ptgt}:
      +map: Family.MapBox<Index.At(n),Core.row_fn(n,m),d> =
        Family.MapBox{Slots.HeadMap{LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp)}}
      +ord: LocalId.OrdinaryAt(Index.At(n),Core.core_family(n,m),d,map) =
        head_is_ordinary(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)))
      g_reflect_set_valued(n,U,m,g,d,map,ord,tab_head_arrow(n,U,tab,d),he,
        g_holds_set_valued(n,U,m,g,model,d,map,ord))
    case HeadSlotInactive{hnp,hemp}:
      +pos: Index.At(n) = Interpret.parent_or_self(n,m,d)
      Bridge.arrow_set_transport(U,
        empty_arrow(U,tab_head(n,U,tab,pos),tab_head(n,U,tab,d)),
        tab_head_arrow(n,U,tab,d),
        Equal.sym(Arrow.Code<U>,tab_head_arrow(n,U,tab,d),
          empty_arrow(U,tab_head(n,U,tab,pos),tab_head(n,U,tab,d)),hemp),
        empty_arrow_set_valued(U,tab_head(n,U,tab,pos),tab_head(n,U,tab,d)))

def head_set_valued(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +aligned: TableAligned(n,U,m,g,tab),
    model: Bridge.LocalIsModel(n,U,m,g), +d: Index.At(n)) ->
    Bridge.ArrowSetValued(U,tab_head_arrow(n,U,tab,d)):
  head_set_valued_dispatch(n,U,m,g,tab,d,
    slot_head(n,U,m,g,tab,d,table_aligned_at(n,U,m,g,tab,aligned,d)),model)

def deref_set_valued_dispatch(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +d: Index.At(n),
    +dsa: DerefSlotAligned<n,U,m,g,tab,d>,
    model: Bridge.LocalIsModel(n,U,m,g)) ->
    Bridge.ArrowSetValued(U,tab_deref_arrow(n,U,tab,d)):
  match dsa:
    case DerefSlotActive{hr,de,dsrc,dtgt}:
      +map: Family.MapBox<Index.At(n),Core.row_fn(n,m),d> =
        Family.MapBox{Slots.DereferenceMap{LocalId.to_enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),hr)}}
      +ord: LocalId.OrdinaryAt(Index.At(n),Core.core_family(n,m),d,map) =
        deref_is_ordinary(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)))
      g_reflect_set_valued(n,U,m,g,d,map,ord,tab_deref_arrow(n,U,tab,d),de,
        g_holds_set_valued(n,U,m,g,model,d,map,ord))
    case DerefSlotInactive{hnr,demp}:
      +tos: Index.At(n) = Interpret.target_or_self(n,m,d)
      Bridge.arrow_set_transport(U,
        empty_arrow(U,tab_head(n,U,tab,d),tab_head(n,U,tab,tos)),
        tab_deref_arrow(n,U,tab,d),
        Equal.sym(Arrow.Code<U>,tab_deref_arrow(n,U,tab,d),
          empty_arrow(U,tab_head(n,U,tab,d),tab_head(n,U,tab,tos)),demp),
        empty_arrow_set_valued(U,tab_head(n,U,tab,d),tab_head(n,U,tab,tos)))

def deref_set_valued(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +aligned: TableAligned(n,U,m,g,tab),
    model: Bridge.LocalIsModel(n,U,m,g), +d: Index.At(n)) ->
    Bridge.ArrowSetValued(U,tab_deref_arrow(n,U,tab,d)):
  deref_set_valued_dispatch(n,U,m,g,tab,d,
    slot_deref(n,U,m,g,tab,d,table_aligned_at(n,U,m,g,tab,aligned,d)),model)

# Transporting relation-backed Iso / BatchedIso across equal Vertex.Code<Pair.LinkPair<U,U>>.
def cast_rel_paired_iso(-U: Data, +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>,
    -H1: Data, -I1: Data,
    +q1: Raw.Code<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),H1>,
    +k1: Fn.Code<H1,I1>,
    +rel1: Vertex.Code<Pair.LinkPair<U,U>>,
    +rel2: Vertex.Code<Pair.LinkPair<U,U>>,
    er: {rel1 == rel2 : Vertex.Code<Pair.LinkPair<U,U>>},
    iso: Iso.Iso<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
      H1,Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,rel1>>,
      I1,Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v)>>,
      q1,
      Arrow.wrap_span(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
        Interpret.RestrictedLink<U,s_v,t_v,rel1>,
        Interpret.rel_span(U,s_v,t_v,rel1)),
      k1,
      Arrow.wrap_key(Interpret.RestrictedLink<U,s_v,t_v,rel1>,
        Pair.LinkPair<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v)>,
        Interpret.rel_key(U,s_v,t_v,rel1))>) ->
    Iso.Iso<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
      H1,Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,rel2>>,
      I1,Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v)>>,
      q1,
      Arrow.wrap_span(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
        Interpret.RestrictedLink<U,s_v,t_v,rel2>,
        Interpret.rel_span(U,s_v,t_v,rel2)),
      k1,
      Arrow.wrap_key(Interpret.RestrictedLink<U,s_v,t_v,rel2>,
        Pair.LinkPair<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v)>,
        Interpret.rel_key(U,s_v,t_v,rel2))>:
  %er : Iso.Iso<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
    H1,Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,_>>,
    I1,Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v)>>,
    q1,
    Arrow.wrap_span(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
      Interpret.RestrictedLink<U,s_v,t_v,_>,
      Interpret.rel_span(U,s_v,t_v,_)),
    k1,
    Arrow.wrap_key(Interpret.RestrictedLink<U,s_v,t_v,_>,
      Pair.LinkPair<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v)>,
      Interpret.rel_key(U,s_v,t_v,_))>
  iso

def cast_rel_batched_iso(-U: Data, +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>,
    -H1: Data, -I1: Data,
    +q1: Raw.Code<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),H1>,
    +k1: Fn.Code<H1,I1>,
    +rel1: Vertex.Code<Pair.LinkPair<U,U>>,
    +rel2: Vertex.Code<Pair.LinkPair<U,U>>,
    er: {rel1 == rel2 : Vertex.Code<Pair.LinkPair<U,U>>},
    iso: BatchedIso.Iso<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
      H1,Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,rel1>>,
      I1,Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v)>>,
      q1,
      Arrow.wrap_span(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
        Interpret.RestrictedLink<U,s_v,t_v,rel1>,
        Interpret.rel_span(U,s_v,t_v,rel1)),
      k1,
      Arrow.wrap_key(Interpret.RestrictedLink<U,s_v,t_v,rel1>,
        Pair.LinkPair<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v)>,
        Interpret.rel_key(U,s_v,t_v,rel1))>) ->
    BatchedIso.Iso<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
      H1,Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,rel2>>,
      I1,Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v)>>,
      q1,
      Arrow.wrap_span(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
        Interpret.RestrictedLink<U,s_v,t_v,rel2>,
        Interpret.rel_span(U,s_v,t_v,rel2)),
      k1,
      Arrow.wrap_key(Interpret.RestrictedLink<U,s_v,t_v,rel2>,
        Pair.LinkPair<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v)>,
        Interpret.rel_key(U,s_v,t_v,rel2))>:
  %er : BatchedIso.Iso<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
    H1,Vertex.Box<Interpret.RestrictedLink<U,s_v,t_v,_>>,
    I1,Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v)>>,
    q1,
    Arrow.wrap_span(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
      Interpret.RestrictedLink<U,s_v,t_v,_>,
      Interpret.rel_span(U,s_v,t_v,_)),
    k1,
    Arrow.wrap_key(Interpret.RestrictedLink<U,s_v,t_v,_>,
      Pair.LinkPair<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v)>,
      Interpret.rel_key(U,s_v,t_v,_))>
  iso

# Role span isomorphisms: head_paired_iso, head_iso, deref_iso, parent_iso, target_iso, inherited_iso.
def head_src_aligned(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab), +d: Index.At(n)) ->
    {Arrow.source(U,tab_head_arrow(n,U,tab,d)) ==
     Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d)) : Vertex.Code<U>}:
  Equal.trans(Vertex.Code<U>,
    Arrow.source(U,tab_head_arrow(n,U,tab,d)),
    tab_head(n,U,tab,Interpret.parent_or_self(n,m,d)),
    Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d)),
    any_head_src(n,U,m,g,tab,d,slot_head(n,U,m,g,tab,d,table_aligned_at(n,U,m,g,tab,aligned,d))),
    Equal.sym(Vertex.Code<U>,
      Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d)),
      tab_head(n,U,tab,Interpret.parent_or_self(n,m,d)),
      normalize_head_eq(n,U,tab,root,Interpret.parent_or_self(n,m,d))))

def head_tgt_aligned(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab), +d: Index.At(n)) ->
    {Arrow.target(U,tab_head_arrow(n,U,tab,d)) ==
     Structural.head_at(n,U,normalize_code(n,U,tab,root),d) : Vertex.Code<U>}:
  Equal.trans(Vertex.Code<U>,
    Arrow.target(U,tab_head_arrow(n,U,tab,d)),
    tab_head(n,U,tab,d),
    Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
    any_head_tgt(n,U,m,g,tab,d,slot_head(n,U,m,g,tab,d,table_aligned_at(n,U,m,g,tab,aligned,d))),
    Equal.sym(Vertex.Code<U>,
      Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
      tab_head(n,U,tab,d),
      normalize_head_eq(n,U,tab,root,d)))

def head_paired_iso_go(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    a5_l: Structural.Copies(5n,NormAdm(n,U,m,g)),
    a5_r: Structural.Copies(5n,NormAdm(n,U,m,g)),
    adms4: Structural.Copies(4n,NormAdm(n,U,m,g)),
    model: Bridge.LocalIsModel(n,U,m,g),
    +d: Index.At(n)) ->
    Iso.Iso<
      Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d)),
      Arrow.Head(U,tab_head_arrow(n,U,tab,d)),
      Vertex.Box<Interpret.RestrictedLink<U,
        Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d)),
        Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
        Structural.contains_at(n,U,normalize_code(n,U,tab,root),d)>>,
      Arrow.Identity(U,tab_head_arrow(n,U,tab,d)),
      Vertex.Box<Pair.LinkPair<
        Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d))>>,
      cast_span(U,tab_head_arrow(n,U,tab,d),
        Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d)),
        Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
        head_src_aligned(n,U,m,g,tab,root,aligned,d),
        head_tgt_aligned(n,U,m,g,tab,root,aligned,d)),
      Arrow.span(U,Interpret.head_arrow(n,U,m,normalize_code(n,U,tab,root),d)),
      Arrow.key(U,tab_head_arrow(n,U,tab,d)),
      Arrow.key(U,Interpret.head_arrow(n,U,m,normalize_code(n,U,tab,root),d))>:
  match adms4:
    case (avp1,(avp2,(avd1,(avd2,ar)))):
      +s: Structural.Configuration<n,U> = normalize_code(n,U,tab,root)
      +pos: Index.At(n) = Interpret.parent_or_self(n,m,d)
      +vp: Vertex.Code<U> = Structural.head_at(n,U,s,pos)
      +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
      +src_eq: {Arrow.source(U,tab_head_arrow(n,U,tab,d)) == vp : Vertex.Code<U>} =
        head_src_aligned(n,U,m,g,tab,root,aligned,d)
      +tgt_eq: {Arrow.target(U,tab_head_arrow(n,U,tab,d)) == vd : Vertex.Code<U>} =
        head_tgt_aligned(n,U,m,g,tab,root,aligned,d)
      cast_rel_paired_iso(U,vp,vd,
        Arrow.Head(U,tab_head_arrow(n,U,tab,d)),
        Arrow.Identity(U,tab_head_arrow(n,U,tab,d)),
        cast_span(U,tab_head_arrow(n,U,tab,d),vp,vd,src_eq,tgt_eq),
        Arrow.key(U,tab_head_arrow(n,U,tab,d)),
        ambient_vertex(U,tab_head_arrow(n,U,tab,d)),
        Structural.contains_at(n,U,s,d),
        Equal.sym(Vertex.Code<Pair.LinkPair<U,U>>,
          Structural.contains_at(n,U,s,d),
          ambient_vertex(U,tab_head_arrow(n,U,tab,d)),
          normalize_contains_eq(n,U,tab,root,d)),
        arrow_to_rel_paired_iso(U,tab_head_arrow(n,U,tab,d),vp,vd,src_eq,tgt_eq,
          tab_head_arrow_valids(5n,n,U,m,g,tab,aligned,d,a5_l,a5_r),
          normalize_admitted(n,U,m,g,tab,root,aligned,avp1)(pos),
          normalize_admitted(n,U,m,g,tab,root,aligned,avp2)(pos),
          normalize_admitted(n,U,m,g,tab,root,aligned,avd1)(d),
          normalize_admitted(n,U,m,g,tab,root,aligned,avd2)(d),
          head_set_valued(n,U,m,g,tab,aligned,model,d)))

def head_paired_iso(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    adms: Structural.Copies(14n,NormAdm(n,U,m,g)),
    model: Bridge.LocalIsModel(n,U,m,g),
    +d: Index.At(n)) ->
    Iso.Iso<
      Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d)),
      Arrow.Head(U,tab_head_arrow(n,U,tab,d)),
      Vertex.Box<Interpret.RestrictedLink<U,
        Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d)),
        Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
        Structural.contains_at(n,U,normalize_code(n,U,tab,root),d)>>,
      Arrow.Identity(U,tab_head_arrow(n,U,tab,d)),
      Vertex.Box<Pair.LinkPair<
        Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d))>>,
      cast_span(U,tab_head_arrow(n,U,tab,d),
        Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d)),
        Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
        head_src_aligned(n,U,m,g,tab,root,aligned,d),
        head_tgt_aligned(n,U,m,g,tab,root,aligned,d)),
      Arrow.span(U,Interpret.head_arrow(n,U,m,normalize_code(n,U,tab,root),d)),
      Arrow.key(U,tab_head_arrow(n,U,tab,d)),
      Arrow.key(U,Interpret.head_arrow(n,U,m,normalize_code(n,U,tab,root),d))>:
  with_split_copies(5n,9n,NormAdm(n,U,m,g),
    Iso.Iso<
      Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d)),
      Arrow.Head(U,tab_head_arrow(n,U,tab,d)),
      Vertex.Box<Interpret.RestrictedLink<U,
        Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d)),
        Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
        Structural.contains_at(n,U,normalize_code(n,U,tab,root),d)>>,
      Arrow.Identity(U,tab_head_arrow(n,U,tab,d)),
      Vertex.Box<Pair.LinkPair<
        Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d))>>,
      cast_span(U,tab_head_arrow(n,U,tab,d),
        Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d)),
        Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
        head_src_aligned(n,U,m,g,tab,root,aligned,d),
        head_tgt_aligned(n,U,m,g,tab,root,aligned,d)),
      Arrow.span(U,Interpret.head_arrow(n,U,m,normalize_code(n,U,tab,root),d)),
      Arrow.key(U,tab_head_arrow(n,U,tab,d)),
      Arrow.key(U,Interpret.head_arrow(n,U,m,normalize_code(n,U,tab,root),d))>,
    adms,
    a5_l => a9 =>
      with_split_copies(5n,4n,NormAdm(n,U,m,g),
        Iso.Iso<
          Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d))),
          Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d)),
          Arrow.Head(U,tab_head_arrow(n,U,tab,d)),
          Vertex.Box<Interpret.RestrictedLink<U,
            Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d)),
            Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
            Structural.contains_at(n,U,normalize_code(n,U,tab,root),d)>>,
          Arrow.Identity(U,tab_head_arrow(n,U,tab,d)),
          Vertex.Box<Pair.LinkPair<
            Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d))),
            Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d))>>,
          cast_span(U,tab_head_arrow(n,U,tab,d),
            Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d)),
            Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
            head_src_aligned(n,U,m,g,tab,root,aligned,d),
            head_tgt_aligned(n,U,m,g,tab,root,aligned,d)),
          Arrow.span(U,Interpret.head_arrow(n,U,m,normalize_code(n,U,tab,root),d)),
          Arrow.key(U,tab_head_arrow(n,U,tab,d)),
          Arrow.key(U,Interpret.head_arrow(n,U,m,normalize_code(n,U,tab,root),d))>,
        a9,
        a5_r => a4 => head_paired_iso_go(n,U,m,g,tab,root,aligned,a5_l,a5_r,a4,model,d)))

def BatchTableInputs(+n: Nat, -U: Data, +tab: ModelTable<n,U>) -> Type:
  (@+d: Index.At(n) -> BatchInjective(U,tab_head(n,U,tab,d))) &
  ((@+d: Index.At(n) -> BatchInjective(U,tab_head(n,U,tab,d))) &
   (@+d: Index.At(n) -> BatchArrowRealizes(U,tab_head_arrow(n,U,tab,d))))

def cast_batch_injective(-U: Data, -v1: Vertex.Code<U>, -v2: Vertex.Code<U>,
    ev: {v1 == v2 : Vertex.Code<U>},
    bi: BatchInjective(U,v1)) -> BatchInjective(U,v2):
  %ev : BatchInjective(U,_)
  bi

def head_iso(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    adms: Structural.Copies(6n,NormAdm(n,U,m,g)),
    bti: BatchTableInputs(n,U,tab),
    model: Bridge.LocalIsModel(n,U,m,g),
    +d: Index.At(n)) ->
    BatchedIso.Iso<
      Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d)),
      Arrow.Head(U,tab_head_arrow(n,U,tab,d)),
      Vertex.Box<Interpret.RestrictedLink<U,
        Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d)),
        Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
        Structural.contains_at(n,U,normalize_code(n,U,tab,root),d)>>,
      Arrow.Identity(U,tab_head_arrow(n,U,tab,d)),
      Vertex.Box<Pair.LinkPair<
        Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d))),
        Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d))>>,
      cast_span(U,tab_head_arrow(n,U,tab,d),
        Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d)),
        Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
        head_src_aligned(n,U,m,g,tab,root,aligned,d),
        head_tgt_aligned(n,U,m,g,tab,root,aligned,d)),
      Arrow.span(U,Interpret.head_arrow(n,U,m,normalize_code(n,U,tab,root),d)),
      Arrow.key(U,tab_head_arrow(n,U,tab,d)),
      Arrow.key(U,Interpret.head_arrow(n,U,m,normalize_code(n,U,tab,root),d))>:
  match adms:
    case (a1,(a2,(a3,(a4,(a5,(a6,ar)))))):
      match bti:
        case (binj1,(binj2,bar)):
          +s: Structural.Configuration<n,U> = normalize_code(n,U,tab,root)
          +pos: Index.At(n) = Interpret.parent_or_self(n,m,d)
          +vp: Vertex.Code<U> = Structural.head_at(n,U,s,pos)
          +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
          +src_eq: {Arrow.source(U,tab_head_arrow(n,U,tab,d)) == vp : Vertex.Code<U>} =
            head_src_aligned(n,U,m,g,tab,root,aligned,d)
          +tgt_eq: {Arrow.target(U,tab_head_arrow(n,U,tab,d)) == vd : Vertex.Code<U>} =
            head_tgt_aligned(n,U,m,g,tab,root,aligned,d)
          cast_rel_batched_iso(U,vp,vd,
            Arrow.Head(U,tab_head_arrow(n,U,tab,d)),
            Arrow.Identity(U,tab_head_arrow(n,U,tab,d)),
            cast_span(U,tab_head_arrow(n,U,tab,d),vp,vd,src_eq,tgt_eq),
            Arrow.key(U,tab_head_arrow(n,U,tab,d)),
            ambient_vertex(U,tab_head_arrow(n,U,tab,d)),
            Structural.contains_at(n,U,s,d),
            Equal.sym(Vertex.Code<Pair.LinkPair<U,U>>,
              Structural.contains_at(n,U,s,d),
              ambient_vertex(U,tab_head_arrow(n,U,tab,d)),
              normalize_contains_eq(n,U,tab,root,d)),
            arrow_to_rel_batched_iso(U,tab_head_arrow(n,U,tab,d),vp,vd,src_eq,tgt_eq,
              tab_head_arrow_valid(n,U,m,g,tab,aligned,d,a1,a2),
              tab_head_arrow_valid(n,U,m,g,tab,aligned,d,a3,a4),
              tab_head_arrow_valid(n,U,m,g,tab,aligned,d,a5,a6),
              bar(d),
              cast_batch_injective(U,tab_head(n,U,tab,pos),vp,
                Equal.sym(Vertex.Code<U>,vp,tab_head(n,U,tab,pos),normalize_head_eq(n,U,tab,root,pos)),
                binj1(pos)),
              cast_batch_injective(U,tab_head(n,U,tab,d),vd,
                Equal.sym(Vertex.Code<U>,vd,tab_head(n,U,tab,d),normalize_head_eq(n,U,tab,root,d)),
                binj2(d)),
              head_set_valued(n,U,m,g,tab,aligned,model,d)))

def deref_src_aligned(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab), +d: Index.At(n)) ->
    {Arrow.source(U,tab_deref_arrow(n,U,tab,d)) ==
     Structural.head_at(n,U,normalize_code(n,U,tab,root),d) : Vertex.Code<U>}:
  Equal.trans(Vertex.Code<U>,
    Arrow.source(U,tab_deref_arrow(n,U,tab,d)),
    tab_head(n,U,tab,d),
    Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
    any_deref_src(n,U,m,g,tab,d,slot_deref(n,U,m,g,tab,d,table_aligned_at(n,U,m,g,tab,aligned,d))),
    Equal.sym(Vertex.Code<U>,
      Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
      tab_head(n,U,tab,d),
      normalize_head_eq(n,U,tab,root,d)))

def deref_tgt_aligned(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab), +d: Index.At(n)) ->
    {Arrow.target(U,tab_deref_arrow(n,U,tab,d)) ==
     Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d)) : Vertex.Code<U>}:
  Equal.trans(Vertex.Code<U>,
    Arrow.target(U,tab_deref_arrow(n,U,tab,d)),
    tab_head(n,U,tab,Interpret.target_or_self(n,m,d)),
    Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d)),
    any_deref_tgt(n,U,m,g,tab,d,slot_deref(n,U,m,g,tab,d,table_aligned_at(n,U,m,g,tab,aligned,d))),
    Equal.sym(Vertex.Code<U>,
      Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d)),
      tab_head(n,U,tab,Interpret.target_or_self(n,m,d)),
      normalize_head_eq(n,U,tab,root,Interpret.target_or_self(n,m,d))))

def deref_iso_go(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    a5_l: Structural.Copies(5n,NormAdm(n,U,m,g)),
    a5_r: Structural.Copies(5n,NormAdm(n,U,m,g)),
    adms4: Structural.Copies(4n,NormAdm(n,U,m,g)),
    model: Bridge.LocalIsModel(n,U,m,g),
    +d: Index.At(n)) ->
    Iso.Iso<
      Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d)),
      Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d))),
      Arrow.Head(U,tab_deref_arrow(n,U,tab,d)),
      Vertex.Box<Interpret.RestrictedLink<U,
        Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
        Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d)),
        Structural.deref_at(n,U,normalize_code(n,U,tab,root),d)>>,
      Arrow.Identity(U,tab_deref_arrow(n,U,tab,d)),
      Vertex.Box<Pair.LinkPair<
        Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d)),
        Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d)))>>,
      cast_span(U,tab_deref_arrow(n,U,tab,d),
        Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
        Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d)),
        deref_src_aligned(n,U,m,g,tab,root,aligned,d),
        deref_tgt_aligned(n,U,m,g,tab,root,aligned,d)),
      Arrow.span(U,Interpret.deref_arrow(n,U,m,normalize_code(n,U,tab,root),d)),
      Arrow.key(U,tab_deref_arrow(n,U,tab,d)),
      Arrow.key(U,Interpret.deref_arrow(n,U,m,normalize_code(n,U,tab,root),d))>:
  match adms4:
    case (avd1,(avd2,(avt1,(avt2,ar)))):
      +s: Structural.Configuration<n,U> = normalize_code(n,U,tab,root)
      +tos: Index.At(n) = Interpret.target_or_self(n,m,d)
      +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
      +vt: Vertex.Code<U> = Structural.head_at(n,U,s,tos)
      +src_eq: {Arrow.source(U,tab_deref_arrow(n,U,tab,d)) == vd : Vertex.Code<U>} =
        deref_src_aligned(n,U,m,g,tab,root,aligned,d)
      +tgt_eq: {Arrow.target(U,tab_deref_arrow(n,U,tab,d)) == vt : Vertex.Code<U>} =
        deref_tgt_aligned(n,U,m,g,tab,root,aligned,d)
      cast_rel_paired_iso(U,vd,vt,
        Arrow.Head(U,tab_deref_arrow(n,U,tab,d)),
        Arrow.Identity(U,tab_deref_arrow(n,U,tab,d)),
        cast_span(U,tab_deref_arrow(n,U,tab,d),vd,vt,src_eq,tgt_eq),
        Arrow.key(U,tab_deref_arrow(n,U,tab,d)),
        ambient_vertex(U,tab_deref_arrow(n,U,tab,d)),
        Structural.deref_at(n,U,s,d),
        Equal.sym(Vertex.Code<Pair.LinkPair<U,U>>,
          Structural.deref_at(n,U,s,d),
          ambient_vertex(U,tab_deref_arrow(n,U,tab,d)),
          normalize_deref_eq(n,U,tab,root,d)),
        arrow_to_rel_paired_iso(U,tab_deref_arrow(n,U,tab,d),vd,vt,src_eq,tgt_eq,
          tab_deref_arrow_valids(5n,n,U,m,g,tab,aligned,d,a5_l,a5_r),
          normalize_admitted(n,U,m,g,tab,root,aligned,avd1)(d),
          normalize_admitted(n,U,m,g,tab,root,aligned,avd2)(d),
          normalize_admitted(n,U,m,g,tab,root,aligned,avt1)(tos),
          normalize_admitted(n,U,m,g,tab,root,aligned,avt2)(tos),
          deref_set_valued(n,U,m,g,tab,aligned,model,d)))

def deref_iso(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    adms: Structural.Copies(14n,NormAdm(n,U,m,g)),
    model: Bridge.LocalIsModel(n,U,m,g),
    +d: Index.At(n)) ->
    Iso.Iso<
      Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d)),
      Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d))),
      Arrow.Head(U,tab_deref_arrow(n,U,tab,d)),
      Vertex.Box<Interpret.RestrictedLink<U,
        Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
        Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d)),
        Structural.deref_at(n,U,normalize_code(n,U,tab,root),d)>>,
      Arrow.Identity(U,tab_deref_arrow(n,U,tab,d)),
      Vertex.Box<Pair.LinkPair<
        Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d)),
        Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d)))>>,
      cast_span(U,tab_deref_arrow(n,U,tab,d),
        Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
        Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d)),
        deref_src_aligned(n,U,m,g,tab,root,aligned,d),
        deref_tgt_aligned(n,U,m,g,tab,root,aligned,d)),
      Arrow.span(U,Interpret.deref_arrow(n,U,m,normalize_code(n,U,tab,root),d)),
      Arrow.key(U,tab_deref_arrow(n,U,tab,d)),
      Arrow.key(U,Interpret.deref_arrow(n,U,m,normalize_code(n,U,tab,root),d))>:
  with_split_copies(5n,9n,NormAdm(n,U,m,g),
    Iso.Iso<
      Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d)),
      Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d))),
      Arrow.Head(U,tab_deref_arrow(n,U,tab,d)),
      Vertex.Box<Interpret.RestrictedLink<U,
        Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
        Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d)),
        Structural.deref_at(n,U,normalize_code(n,U,tab,root),d)>>,
      Arrow.Identity(U,tab_deref_arrow(n,U,tab,d)),
      Vertex.Box<Pair.LinkPair<
        Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d)),
        Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d)))>>,
      cast_span(U,tab_deref_arrow(n,U,tab,d),
        Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
        Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d)),
        deref_src_aligned(n,U,m,g,tab,root,aligned,d),
        deref_tgt_aligned(n,U,m,g,tab,root,aligned,d)),
      Arrow.span(U,Interpret.deref_arrow(n,U,m,normalize_code(n,U,tab,root),d)),
      Arrow.key(U,tab_deref_arrow(n,U,tab,d)),
      Arrow.key(U,Interpret.deref_arrow(n,U,m,normalize_code(n,U,tab,root),d))>,
    adms,
    a5_l => a9 =>
      with_split_copies(5n,4n,NormAdm(n,U,m,g),
        Iso.Iso<
          Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d)),
          Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d))),
          Arrow.Head(U,tab_deref_arrow(n,U,tab,d)),
          Vertex.Box<Interpret.RestrictedLink<U,
            Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
            Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d)),
            Structural.deref_at(n,U,normalize_code(n,U,tab,root),d)>>,
          Arrow.Identity(U,tab_deref_arrow(n,U,tab,d)),
          Vertex.Box<Pair.LinkPair<
            Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d)),
            Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d)))>>,
          cast_span(U,tab_deref_arrow(n,U,tab,d),
            Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
            Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d)),
            deref_src_aligned(n,U,m,g,tab,root,aligned,d),
            deref_tgt_aligned(n,U,m,g,tab,root,aligned,d)),
          Arrow.span(U,Interpret.deref_arrow(n,U,m,normalize_code(n,U,tab,root),d)),
          Arrow.key(U,tab_deref_arrow(n,U,tab,d)),
          Arrow.key(U,Interpret.deref_arrow(n,U,m,normalize_code(n,U,tab,root),d))>,
        a9,
        a5_r => a4 => deref_iso_go(n,U,m,g,tab,root,aligned,a5_l,a5_r,a4,model,d)))

# Parent & Target isomorphisms via reflected Inverse and Commutation witnesses.
def inverse_formula_binding(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +d: Index.At(n),
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool}) ->
    Graph.Code<Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>>:
  Graph.compose(Arity.Opposite,Bool,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
    Vertex.Code<U>,Arrow.Code<U>,
    Graph.compose(Arity.Opposite,Bool,
      Family.ClassBox<Index.At(n),Core.row_fn(n,m),d>,
      Family.MapBox<Index.At(n),Core.row_fn(n,m),d>,
      Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      LocalBank.inverse_local(Index.At(n),Core.row_fn(n,m),d,hp),
      LocalBank.role_binding(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),d)),
    g)

def LocalInverseWitnesses(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  @+d: Index.At(n) ->
    @+hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool} ->
    InverseWitness<U,inverse_formula_binding(n,U,m,g,d,hp)>

def commutation_formula_binding(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +d: Index.At(n),
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool},
    +hr: {ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))) == True{} : Bool}) ->
    Graph.Code<Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>>:
  Graph.compose(Arity.Triangle,Arity.TriangleEdge,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
    Vertex.Code<U>,Arrow.Code<U>,
    Graph.compose(Arity.Triangle,Arity.TriangleEdge,
      Family.ClassBox<Index.At(n),Core.row_fn(n,m),d>,
      Family.MapBox<Index.At(n),Core.row_fn(n,m),d>,
      Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      LocalBank.triangle_local(Index.At(n),Core.row_fn(n,m),d,hp,hr),
      LocalBank.role_binding(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),d)),
    g)

def LocalCommutationWitnesses(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  @+d: Index.At(n) ->
    @+hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool} ->
    @+hr: {ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))) == True{} : Bool} ->
    CommutationWitness<U,commutation_formula_binding(n,U,m,g,d,hp,hr)>

def compose_graph_vertex_at(-A: Data, -R: Data, -V: Data, -E: Data, -W: Data, -F: Data,
    +b: Graph.Code<A,R,V,E>, +g: Graph.Code<V,E,W,F>,
    -a: A, +mid: V, +w: W,
    +bm: GraphVertexAt(A,R,V,E,b,a,mid),
    +gw: GraphVertexAt(V,E,W,F,g,mid,w)) ->
    Fn.At(A,W,Graph.vertex_code(A,R,W,F,Graph.compose(A,R,V,E,W,F,b,g)),a,w):
  match b g:
    case Graph.Code{Fn.Code{bv},be} Graph.Code{Fn.Code{gv},ge}:
      Equal.sym(W,gv(bv(a)),w,
        Equal.trans(W,gv(bv(a)),gv(mid),w,Equal.cong(V,W,gv,bv(a),mid,bm),gw))

def compose_graph_edge_at(-A: Data, -R: Data, -V: Data, -E: Data, -W: Data, -F: Data,
    +b: Graph.Code<A,R,V,E>, +g: Graph.Code<V,E,W,F>,
    -r: R, +mid: E, +f: F,
    +bm: GraphEdgeAt(A,R,V,E,b,r,mid),
    +gf: GraphEdgeAt(V,E,W,F,g,mid,f)) ->
    Fn.At(R,F,Graph.edge_code(A,R,W,F,Graph.compose(A,R,V,E,W,F,b,g)),r,f):
  match b g:
    case Graph.Code{bv,Fn.Code{be}} Graph.Code{gv,Fn.Code{ge}}:
      Equal.sym(F,ge(be(r)),f,
        Equal.trans(F,ge(be(r)),ge(mid),f,Equal.cong(E,F,ge,be(r),mid,bm),gf))

def parent_src_aligned(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    +d: Index.At(n),
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool}) ->
    {Arrow.source(U,tab_parent_arrow(n,U,tab,d)) ==
     Structural.head_at(n,U,normalize_code(n,U,tab,root),d) : Vertex.Code<U>}:
  Equal.trans(Vertex.Code<U>,
    Arrow.source(U,tab_parent_arrow(n,U,tab,d)),
    tab_head(n,U,tab,d),
    Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
    active_parent_src(n,U,m,g,tab,d,slot_head(n,U,m,g,tab,d,table_aligned_at(n,U,m,g,tab,aligned,d)),hp),
    Equal.sym(Vertex.Code<U>,
      Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
      tab_head(n,U,tab,d),
      normalize_head_eq(n,U,tab,root,d)))

def parent_tgt_aligned(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    +d: Index.At(n),
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool}) ->
    {Arrow.target(U,tab_parent_arrow(n,U,tab,d)) ==
     Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d)) : Vertex.Code<U>}:
  Equal.trans(Vertex.Code<U>,
    Arrow.target(U,tab_parent_arrow(n,U,tab,d)),
    tab_head(n,U,tab,Interpret.parent_or_self(n,m,d)),
    Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d)),
    active_parent_tgt(n,U,m,g,tab,d,slot_head(n,U,m,g,tab,d,table_aligned_at(n,U,m,g,tab,aligned,d)),hp),
    Equal.sym(Vertex.Code<U>,
      Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d)),
      tab_head(n,U,tab,Interpret.parent_or_self(n,m,d)),
      normalize_head_eq(n,U,tab,root,Interpret.parent_or_self(n,m,d))))

def ParentIsoType(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    +d: Index.At(n),
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool}) -> Type:
  Iso.Iso<
    Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d)),
    Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d))),
    Arrow.Head(U,tab_parent_arrow(n,U,tab,d)),
    Vertex.Box<Interpret.RestrictedLink<U,
      Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d)),
      Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
      Structural.contains_at(n,U,normalize_code(n,U,tab,root),d)>>,
    Arrow.Identity(U,tab_parent_arrow(n,U,tab,d)),
    Vertex.Box<Pair.LinkPair<
      Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d))),
      Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d))>>,
    cast_span(U,tab_parent_arrow(n,U,tab,d),
      Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
      Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d)),
      parent_src_aligned(n,U,m,g,tab,root,aligned,d,hp),
      parent_tgt_aligned(n,U,m,g,tab,root,aligned,d,hp)),
    Arrow.span(U,Interpret.parent_arrow(n,U,m,normalize_code(n,U,tab,root),d)),
    Arrow.key(U,tab_parent_arrow(n,U,tab,d)),
    Arrow.key(U,Interpret.parent_arrow(n,U,m,normalize_code(n,U,tab,root),d))>

def parent_iso_go(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    a4_hl: Structural.Copies(4n,NormAdm(n,U,m,g)),
    a4_hr: Structural.Copies(4n,NormAdm(n,U,m,g)),
    a4_p: Structural.Copies(4n,NormAdm(n,U,m,g)),
    a8_vp: Structural.Copies(8n,NormAdm(n,U,m,g)),
    a8_vd: Structural.Copies(8n,NormAdm(n,U,m,g)),
    adms_head: Structural.Copies(14n,NormAdm(n,U,m,g)),
    model: Bridge.LocalIsModel(n,U,m,g),
    inv_ws: LocalInverseWitnesses(n,U,m,g),
    +d: Index.At(n),
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool}) ->
    ParentIsoType(n,U,m,g,tab,root,aligned,d,hp):
  +s: Structural.Configuration<n,U> = normalize_code(n,U,tab,root)
  +pos: Index.At(n) = Interpret.parent_or_self(n,m,d)
  +vp: Vertex.Code<U> = Structural.head_at(n,U,s,pos)
  +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
  +hsa: HeadSlotAligned<n,U,m,g,tab,d> =
    slot_head(n,U,m,g,tab,d,table_aligned_at(n,U,m,g,tab,aligned,d))
  +b_role: Graph.Code<Arity.Opposite,Bool,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>> =
    Graph.compose(Arity.Opposite,Bool,
      Family.ClassBox<Index.At(n),Core.row_fn(n,m),d>,
      Family.MapBox<Index.At(n),Core.row_fn(n,m),d>,
      Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      LocalBank.inverse_local(Index.At(n),Core.row_fn(n,m),d,hp),
      LocalBank.role_binding(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),d))
  +h_arr: Arrow.Code<U> = tab_head_arrow(n,U,tab,d)
  +p_arr: Arrow.Code<U> = tab_parent_arrow(n,U,tab,d)
  +hsrc: {Arrow.source(U,h_arr) == vp : Vertex.Code<U>} = head_src_aligned(n,U,m,g,tab,root,aligned,d)
  +htgt: {Arrow.target(U,h_arr) == vd : Vertex.Code<U>} = head_tgt_aligned(n,U,m,g,tab,root,aligned,d)
  +psrc: {Arrow.source(U,p_arr) == vd : Vertex.Code<U>} = parent_src_aligned(n,U,m,g,tab,root,aligned,d,hp)
  +ptgt: {Arrow.target(U,p_arr) == vp : Vertex.Code<U>} = parent_tgt_aligned(n,U,m,g,tab,root,aligned,d,hp)
  +evp: {tab_head(n,U,tab,pos) == vp : Vertex.Code<U>} =
    Equal.sym(Vertex.Code<U>,vp,tab_head(n,U,tab,pos),normalize_head_eq(n,U,tab,root,pos))
  +evd: {tab_head(n,U,tab,d) == vd : Vertex.Code<U>} =
    Equal.sym(Vertex.Code<U>,vd,tab_head(n,U,tab,d),normalize_head_eq(n,U,tab,root,d))
  inv_e: Path.Inverse(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
      Arrow.Head(U,h_arr),Arrow.Head(U,p_arr),
      Arrow.Identity(U,h_arr),Arrow.Identity(U,p_arr),
      cast_span(U,h_arr,vp,vd,hsrc,htgt),
      cast_span(U,p_arr,vd,vp,psrc,ptgt),
      Arrow.key(U,h_arr),Arrow.key(U,p_arr)) =
    reflect_inverse(U,
      inverse_formula_binding(n,U,m,g,d,hp),
      vp,vd,h_arr,p_arr,
      compose_graph_vertex_at(Arity.Opposite,Bool,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
        Vertex.Code<U>,Arrow.Code<U>,b_role,g,Arity.Left{},pos,vp,{==},
        gva_with_eq(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
          g,pos,tab_head(n,U,tab,pos),vp,
          slot_vertex_at(n,U,m,g,tab,pos,table_aligned_at(n,U,m,g,tab,aligned,pos)),evp)),
      compose_graph_vertex_at(Arity.Opposite,Bool,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
        Vertex.Code<U>,Arrow.Code<U>,b_role,g,Arity.Right{},d,vd,{==},
        gva_with_eq(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
          g,d,tab_head(n,U,tab,d),vd,
          slot_vertex_at(n,U,m,g,tab,d,table_aligned_at(n,U,m,g,tab,aligned,d)),evd)),
      compose_graph_edge_at(Arity.Opposite,Bool,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
        Vertex.Code<U>,Arrow.Code<U>,b_role,g,False{},
        FamOcc.Ordinary{d,Family.MapBox{Slots.HeadMap{LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp)}}},
        h_arr,{==},active_head_edge(n,U,m,g,tab,d,hsa,hp)),
      compose_graph_edge_at(Arity.Opposite,Bool,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
        Vertex.Code<U>,Arrow.Code<U>,b_role,g,True{},
        FamOcc.Ordinary{d,Family.MapBox{Slots.ParentMap{LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp)}}},
        p_arr,{==},active_parent_edge(n,U,m,g,tab,d,hsa,hp)),
      hsrc,htgt,psrc,ptgt,
      tab_head_arrow_valids(4n,n,U,m,g,tab,aligned,d,a4_hl,a4_hr),
      tab_parent_arrow_valids(4n,n,U,m,g,tab,aligned,d,hp,a4_p),
      norm_vertex_valids_at(8n,n,U,m,g,tab,root,aligned,pos,a8_vp),
      norm_vertex_valids_at(8n,n,U,m,g,tab,root,aligned,d,a8_vd),
      inv_ws(d,hp))
  Iso.trans(
    Vertex.Carrier(U,vd),Vertex.Carrier(U,vp),
    Arrow.Head(U,p_arr),Arrow.Head(U,h_arr),
    Vertex.Box<Interpret.RestrictedLink<U,vp,vd,Structural.contains_at(n,U,s,d)>>,
    Arrow.Identity(U,p_arr),Arrow.Identity(U,h_arr),
    Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>>,
    cast_span(U,p_arr,vd,vp,psrc,ptgt),
    Raw.inverse(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Arrow.Head(U,h_arr),
      cast_span(U,h_arr,vp,vd,hsrc,htgt)),
    Arrow.span(U,Interpret.parent_arrow(n,U,m,s,d)),
    Arrow.key(U,p_arr),Arrow.key(U,h_arr),
    Arrow.key(U,Interpret.parent_arrow(n,U,m,s,d)),
    Iso.symm(Vertex.Carrier(U,vd),Vertex.Carrier(U,vp),
      Arrow.Head(U,h_arr),Arrow.Head(U,p_arr),
      Arrow.Identity(U,h_arr),Arrow.Identity(U,p_arr),
      Raw.inverse(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Arrow.Head(U,h_arr),
        cast_span(U,h_arr,vp,vd,hsrc,htgt)),
      cast_span(U,p_arr,vd,vp,psrc,ptgt),
      Arrow.key(U,h_arr),Arrow.key(U,p_arr),inv_e),
    InvIso.lift(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
      Arrow.Head(U,h_arr),
      Vertex.Box<Interpret.RestrictedLink<U,vp,vd,Structural.contains_at(n,U,s,d)>>,
      Arrow.Identity(U,h_arr),
      Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>>,
      cast_span(U,h_arr,vp,vd,hsrc,htgt),
      Arrow.span(U,Interpret.head_arrow(n,U,m,s,d)),
      Arrow.key(U,h_arr),
      Arrow.key(U,Interpret.head_arrow(n,U,m,s,d)),
      head_paired_iso(n,U,m,g,tab,root,aligned,adms_head,model,d)))

def parent_iso(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    adms: Structural.Copies(42n,NormAdm(n,U,m,g)),
    model: Bridge.LocalIsModel(n,U,m,g),
    inv_ws: LocalInverseWitnesses(n,U,m,g),
    +d: Index.At(n),
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool}) ->
    ParentIsoType(n,U,m,g,tab,root,aligned,d,hp):
  with_split_copies(4n,38n,NormAdm(n,U,m,g),ParentIsoType(n,U,m,g,tab,root,aligned,d,hp),adms,a4_hl => r1 =>
    with_split_copies(4n,34n,NormAdm(n,U,m,g),ParentIsoType(n,U,m,g,tab,root,aligned,d,hp),r1,a4_hr => r2 =>
      with_split_copies(4n,30n,NormAdm(n,U,m,g),ParentIsoType(n,U,m,g,tab,root,aligned,d,hp),r2,a4_p => r3 =>
        with_split_copies(8n,22n,NormAdm(n,U,m,g),ParentIsoType(n,U,m,g,tab,root,aligned,d,hp),r3,a8_vp => r4 =>
          with_split_copies(8n,14n,NormAdm(n,U,m,g),ParentIsoType(n,U,m,g,tab,root,aligned,d,hp),r4,a8_vd => a14_h =>
            parent_iso_go(n,U,m,g,tab,root,aligned,a4_hl,a4_hr,a4_p,a8_vp,a8_vd,a14_h,model,inv_ws,d,hp))))))

def target_src_aligned(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    +d: Index.At(n),
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool},
    +hr: {ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))) == True{} : Bool}) ->
    {Arrow.source(U,tab_target_arrow(n,U,tab,d)) ==
     Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d)) : Vertex.Code<U>}:
  Equal.trans(Vertex.Code<U>,
    Arrow.source(U,tab_target_arrow(n,U,tab,d)),
    tab_head(n,U,tab,Interpret.parent_or_self(n,m,d)),
    Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d)),
    active_target_src(n,U,m,g,tab,d,slot_target(n,U,m,g,tab,d,table_aligned_at(n,U,m,g,tab,aligned,d)),hp,hr),
    Equal.sym(Vertex.Code<U>,
      Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d)),
      tab_head(n,U,tab,Interpret.parent_or_self(n,m,d)),
      normalize_head_eq(n,U,tab,root,Interpret.parent_or_self(n,m,d))))

def target_tgt_aligned(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    +d: Index.At(n),
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool},
    +hr: {ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))) == True{} : Bool}) ->
    {Arrow.target(U,tab_target_arrow(n,U,tab,d)) ==
     Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d)) : Vertex.Code<U>}:
  Equal.trans(Vertex.Code<U>,
    Arrow.target(U,tab_target_arrow(n,U,tab,d)),
    tab_head(n,U,tab,Interpret.target_or_self(n,m,d)),
    Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d)),
    active_target_tgt(n,U,m,g,tab,d,slot_target(n,U,m,g,tab,d,table_aligned_at(n,U,m,g,tab,aligned,d)),hp,hr),
    Equal.sym(Vertex.Code<U>,
      Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d)),
      tab_head(n,U,tab,Interpret.target_or_self(n,m,d)),
      normalize_head_eq(n,U,tab,root,Interpret.target_or_self(n,m,d))))

def TargetIsoType(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    +d: Index.At(n),
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool},
    +hr: {ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))) == True{} : Bool}) -> Type:
  Iso.Iso<
    Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d))),
    Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d))),
    Arrow.Head(U,tab_target_arrow(n,U,tab,d)),
    Arrow.Head(U,Interpret.target_arrow(n,U,m,normalize_code(n,U,tab,root),d)),
    Arrow.Identity(U,tab_target_arrow(n,U,tab,d)),
    Arrow.Identity(U,Interpret.target_arrow(n,U,m,normalize_code(n,U,tab,root),d)),
    cast_span(U,tab_target_arrow(n,U,tab,d),
      Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d)),
      Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d)),
      target_src_aligned(n,U,m,g,tab,root,aligned,d,hp,hr),
      target_tgt_aligned(n,U,m,g,tab,root,aligned,d,hp,hr)),
    Arrow.span(U,Interpret.target_arrow(n,U,m,normalize_code(n,U,tab,root),d)),
    Arrow.key(U,tab_target_arrow(n,U,tab,d)),
    Arrow.key(U,Interpret.target_arrow(n,U,m,normalize_code(n,U,tab,root),d))>

def target_iso_chain(-A: Data, -B: Data, -C: Data,
    -H1: Data, -K1: Data, -M1: Data,
    -H2: Data, -K2: Data, -M2: Data,
    -I1: Data, -J1: Data, -L1: Data,
    -I2: Data, -J2: Data, -L2: Data,
    +q1: Raw.Code<A,B,H1>, +r1: Raw.Code<B,C,K1>, +s1: Raw.Code<A,C,M1>,
    +q2: Raw.Code<A,B,H2>, +r2: Raw.Code<B,C,K2>, +s2: Raw.Code<A,C,M2>,
    +kh1: Fn.Code<H1,I1>, +kd1: Fn.Code<K1,J1>, +kt1: Fn.Code<M1,L1>,
    +kh2: Fn.Code<H2,I2>, +kd2: Fn.Code<K2,J2>, +kt2: Fn.Code<M2,L2>,
    comm_e: Path.Commutation(A,B,C,H1,K1,M1,I1,J1,L1,q1,r1,s1,kh1,kd1,kt1),
    iso_h: Iso.Iso<A,B,H1,H2,I1,I2,q1,q2,kh1,kh2>,
    iso_d: Iso.Iso<B,C,K1,K2,J1,J2,r1,r2,kd1,kd2>,
    comm_norm: Path.Commutation(A,B,C,H2,K2,M2,I2,J2,L2,q2,r2,s2,kh2,kd2,kt2)) ->
    Iso.Iso<A,C,M1,M2,L1,L2,s1,s2,kt1,kt2>:
  Iso.trans(A,C,
    M1,Composition.Head(A,B,C,H2,K2,q2,r2),M2,
    L1,Pair.LinkPair<I2,J2>,L2,
    s1,Key.composition(A,B,C,H2,K2,q2,r2),s2,
    kt1,Key.pullback_key(A,B,C,H2,K2,I2,J2,q2,r2,kh2,kd2),kt2,
    Iso.trans(A,C,
      M1,Composition.Head(A,B,C,H1,K1,q1,r1),Composition.Head(A,B,C,H2,K2,q2,r2),
      L1,Pair.LinkPair<I1,J1>,Pair.LinkPair<I2,J2>,
      s1,Key.composition(A,B,C,H1,K1,q1,r1),Key.composition(A,B,C,H2,K2,q2,r2),
      kt1,
      Key.pullback_key(A,B,C,H1,K1,I1,J1,q1,r1,kh1,kd1),
      Key.pullback_key(A,B,C,H2,K2,I2,J2,q2,r2,kh2,kd2),
      Iso.symm(A,C,
        Composition.Head(A,B,C,H1,K1,q1,r1),M1,
        Pair.LinkPair<I1,J1>,L1,
        Key.composition(A,B,C,H1,K1,q1,r1),s1,
        Key.pullback_key(A,B,C,H1,K1,I1,J1,q1,r1,kh1,kd1),kt1,
        comm_e),
      Composition.lift(A,B,C,H1,K1,H2,K2,I1,J1,I2,J2,q1,r1,q2,r2,kh1,kd1,kh2,kd2,iso_h,iso_d)),
    comm_norm)

def target_iso_go(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    a4_hl: Structural.Copies(4n,NormAdm(n,U,m,g)),
    a4_hr: Structural.Copies(4n,NormAdm(n,U,m,g)),
    a4_dl: Structural.Copies(4n,NormAdm(n,U,m,g)),
    a4_dr: Structural.Copies(4n,NormAdm(n,U,m,g)),
    a4_t: Structural.Copies(4n,NormAdm(n,U,m,g)),
    a8_vp: Structural.Copies(8n,NormAdm(n,U,m,g)),
    a8_vd: Structural.Copies(8n,NormAdm(n,U,m,g)),
    a8_vt: Structural.Copies(8n,NormAdm(n,U,m,g)),
    adms_hd: Structural.Copies(14n,NormAdm(n,U,m,g)),
    adms_dr: Structural.Copies(14n,NormAdm(n,U,m,g)),
    model1: Bridge.LocalIsModel(n,U,m,g),
    model2: Bridge.LocalIsModel(n,U,m,g),
    comm_ws: LocalCommutationWitnesses(n,U,m,g),
    +d: Index.At(n),
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool},
    +hr: {ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))) == True{} : Bool}) ->
    TargetIsoType(n,U,m,g,tab,root,aligned,d,hp,hr):
  +s: Structural.Configuration<n,U> = normalize_code(n,U,tab,root)
  +pos: Index.At(n) = Interpret.parent_or_self(n,m,d)
  +tos: Index.At(n) = Interpret.target_or_self(n,m,d)
  +vp: Vertex.Code<U> = Structural.head_at(n,U,s,pos)
  +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
  +vt: Vertex.Code<U> = Structural.head_at(n,U,s,tos)
  +hsa: HeadSlotAligned<n,U,m,g,tab,d> =
    slot_head(n,U,m,g,tab,d,table_aligned_at(n,U,m,g,tab,aligned,d))
  +dsa: DerefSlotAligned<n,U,m,g,tab,d> =
    slot_deref(n,U,m,g,tab,d,table_aligned_at(n,U,m,g,tab,aligned,d))
  +tsa: TargetSlotAligned<n,U,m,g,tab,d> =
    slot_target(n,U,m,g,tab,d,table_aligned_at(n,U,m,g,tab,aligned,d))
  +b_role: Graph.Code<Arity.Triangle,Arity.TriangleEdge,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>> =
    Graph.compose(Arity.Triangle,Arity.TriangleEdge,
      Family.ClassBox<Index.At(n),Core.row_fn(n,m),d>,
      Family.MapBox<Index.At(n),Core.row_fn(n,m),d>,
      Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      LocalBank.triangle_local(Index.At(n),Core.row_fn(n,m),d,hp,hr),
      LocalBank.role_binding(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),d))
  +h_arr: Arrow.Code<U> = tab_head_arrow(n,U,tab,d)
  +d_arr: Arrow.Code<U> = tab_deref_arrow(n,U,tab,d)
  +t_arr: Arrow.Code<U> = tab_target_arrow(n,U,tab,d)
  +hsrc: {Arrow.source(U,h_arr) == vp : Vertex.Code<U>} = head_src_aligned(n,U,m,g,tab,root,aligned,d)
  +htgt: {Arrow.target(U,h_arr) == vd : Vertex.Code<U>} = head_tgt_aligned(n,U,m,g,tab,root,aligned,d)
  +dsrc: {Arrow.source(U,d_arr) == vd : Vertex.Code<U>} = deref_src_aligned(n,U,m,g,tab,root,aligned,d)
  +dtgt: {Arrow.target(U,d_arr) == vt : Vertex.Code<U>} = deref_tgt_aligned(n,U,m,g,tab,root,aligned,d)
  +tsrc: {Arrow.source(U,t_arr) == vp : Vertex.Code<U>} = target_src_aligned(n,U,m,g,tab,root,aligned,d,hp,hr)
  +ttgt: {Arrow.target(U,t_arr) == vt : Vertex.Code<U>} = target_tgt_aligned(n,U,m,g,tab,root,aligned,d,hp,hr)
  +evp: {tab_head(n,U,tab,pos) == vp : Vertex.Code<U>} =
    Equal.sym(Vertex.Code<U>,vp,tab_head(n,U,tab,pos),normalize_head_eq(n,U,tab,root,pos))
  +evd: {tab_head(n,U,tab,d) == vd : Vertex.Code<U>} =
    Equal.sym(Vertex.Code<U>,vd,tab_head(n,U,tab,d),normalize_head_eq(n,U,tab,root,d))
  +evt: {tab_head(n,U,tab,tos) == vt : Vertex.Code<U>} =
    Equal.sym(Vertex.Code<U>,vt,tab_head(n,U,tab,tos),normalize_head_eq(n,U,tab,root,tos))
  +en_p: Slots.Enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d))) =
    LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp)
  +en_r: Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)))) =
    LocalId.to_enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),hr)
  comm_e: Path.Commutation(
      Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
      Arrow.Head(U,h_arr),Arrow.Head(U,d_arr),Arrow.Head(U,t_arr),
      Arrow.Identity(U,h_arr),Arrow.Identity(U,d_arr),Arrow.Identity(U,t_arr),
      cast_span(U,h_arr,vp,vd,hsrc,htgt),
      cast_span(U,d_arr,vd,vt,dsrc,dtgt),
      cast_span(U,t_arr,vp,vt,tsrc,ttgt),
      Arrow.key(U,h_arr),Arrow.key(U,d_arr),Arrow.key(U,t_arr)) =
    reflect_commutation(U,
      commutation_formula_binding(n,U,m,g,d,hp,hr),
      vp,vd,vt,h_arr,d_arr,t_arr,
      compose_graph_vertex_at(Arity.Triangle,Arity.TriangleEdge,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
        Vertex.Code<U>,Arrow.Code<U>,b_role,g,Arity.First{},pos,vp,{==},
        gva_with_eq(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
          g,pos,tab_head(n,U,tab,pos),vp,
          slot_vertex_at(n,U,m,g,tab,pos,table_aligned_at(n,U,m,g,tab,aligned,pos)),evp)),
      compose_graph_vertex_at(Arity.Triangle,Arity.TriangleEdge,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
        Vertex.Code<U>,Arrow.Code<U>,b_role,g,Arity.Middle{},d,vd,{==},
        gva_with_eq(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
          g,d,tab_head(n,U,tab,d),vd,
          slot_vertex_at(n,U,m,g,tab,d,table_aligned_at(n,U,m,g,tab,aligned,d)),evd)),
      compose_graph_vertex_at(Arity.Triangle,Arity.TriangleEdge,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
        Vertex.Code<U>,Arrow.Code<U>,b_role,g,Arity.Last{},tos,vt,{==},
        gva_with_eq(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
          g,tos,tab_head(n,U,tab,tos),vt,
          slot_vertex_at(n,U,m,g,tab,tos,table_aligned_at(n,U,m,g,tab,aligned,tos)),evt)),
      compose_graph_edge_at(Arity.Triangle,Arity.TriangleEdge,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
        Vertex.Code<U>,Arrow.Code<U>,b_role,g,Arity.FirstArrow{},
        FamOcc.Ordinary{d,Family.MapBox{Slots.HeadMap{en_p}}},
        h_arr,{==},active_head_edge(n,U,m,g,tab,d,hsa,hp)),
      compose_graph_edge_at(Arity.Triangle,Arity.TriangleEdge,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
        Vertex.Code<U>,Arrow.Code<U>,b_role,g,Arity.SecondArrow{},
        FamOcc.Ordinary{d,Family.MapBox{Slots.DereferenceMap{en_r}}},
        d_arr,{==},active_deref_edge_en(n,U,m,g,tab,d,dsa,en_r)),
      compose_graph_edge_at(Arity.Triangle,Arity.TriangleEdge,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
        Vertex.Code<U>,Arrow.Code<U>,b_role,g,Arity.DirectArrow{},
        FamOcc.Ordinary{d,Family.MapBox{Slots.TargetMap{en_p,en_r}}},
        t_arr,{==},active_target_edge(n,U,m,g,tab,d,tsa,hp,hr)),
      hsrc,htgt,dsrc,dtgt,tsrc,ttgt,
      tab_head_arrow_valids(4n,n,U,m,g,tab,aligned,d,a4_hl,a4_hr),
      tab_deref_arrow_valids(4n,n,U,m,g,tab,aligned,d,a4_dl,a4_dr),
      tab_target_arrow_valids(4n,n,U,m,g,tab,aligned,d,hp,hr,a4_t),
      norm_vertex_valids_at(8n,n,U,m,g,tab,root,aligned,pos,a8_vp),
      norm_vertex_valids_at(8n,n,U,m,g,tab,root,aligned,d,a8_vd),
      norm_vertex_valids_at(8n,n,U,m,g,tab,root,aligned,tos,a8_vt),
      comm_ws(d,hp,hr))
  target_iso_chain(
    Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
    Arrow.Head(U,h_arr),Arrow.Head(U,d_arr),Arrow.Head(U,t_arr),
    Vertex.Box<Interpret.RestrictedLink<U,vp,vd,Structural.contains_at(n,U,s,d)>>,
    Vertex.Box<Interpret.RestrictedLink<U,vd,vt,Structural.deref_at(n,U,s,d)>>,
    Arrow.Head(U,Interpret.target_arrow(n,U,m,s,d)),
    Arrow.Identity(U,h_arr),Arrow.Identity(U,d_arr),Arrow.Identity(U,t_arr),
    Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>>,
    Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>>,
    Arrow.Identity(U,Interpret.target_arrow(n,U,m,s,d)),
    cast_span(U,h_arr,vp,vd,hsrc,htgt),
    cast_span(U,d_arr,vd,vt,dsrc,dtgt),
    cast_span(U,t_arr,vp,vt,tsrc,ttgt),
    Arrow.span(U,Interpret.head_arrow(n,U,m,s,d)),
    Arrow.span(U,Interpret.deref_arrow(n,U,m,s,d)),
    Arrow.span(U,Interpret.target_arrow(n,U,m,s,d)),
    Arrow.key(U,h_arr),Arrow.key(U,d_arr),Arrow.key(U,t_arr),
    Arrow.key(U,Interpret.head_arrow(n,U,m,s,d)),
    Arrow.key(U,Interpret.deref_arrow(n,U,m,s,d)),
    Arrow.key(U,Interpret.target_arrow(n,U,m,s,d)),
    comm_e,
    head_paired_iso(n,U,m,g,tab,root,aligned,adms_hd,model1,d),
    deref_iso(n,U,m,g,tab,root,aligned,adms_dr,model2,d),
    Interpret.target_commutes(n,U,m,s,d))

def target_iso(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    adms: Structural.Copies(72n,NormAdm(n,U,m,g)),
    model1: Bridge.LocalIsModel(n,U,m,g),
    model2: Bridge.LocalIsModel(n,U,m,g),
    comm_ws: LocalCommutationWitnesses(n,U,m,g),
    +d: Index.At(n),
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool},
    +hr: {ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))) == True{} : Bool}) ->
    TargetIsoType(n,U,m,g,tab,root,aligned,d,hp,hr):
  with_split_copies(4n,68n,NormAdm(n,U,m,g),TargetIsoType(n,U,m,g,tab,root,aligned,d,hp,hr),adms,a4_hl => r1 =>
    with_split_copies(4n,64n,NormAdm(n,U,m,g),TargetIsoType(n,U,m,g,tab,root,aligned,d,hp,hr),r1,a4_hr => r2 =>
      with_split_copies(4n,60n,NormAdm(n,U,m,g),TargetIsoType(n,U,m,g,tab,root,aligned,d,hp,hr),r2,a4_dl => r3 =>
        with_split_copies(4n,56n,NormAdm(n,U,m,g),TargetIsoType(n,U,m,g,tab,root,aligned,d,hp,hr),r3,a4_dr => r4 =>
          with_split_copies(4n,52n,NormAdm(n,U,m,g),TargetIsoType(n,U,m,g,tab,root,aligned,d,hp,hr),r4,a4_t => r5 =>
            with_split_copies(8n,44n,NormAdm(n,U,m,g),TargetIsoType(n,U,m,g,tab,root,aligned,d,hp,hr),r5,a8_vp => r6 =>
              with_split_copies(8n,36n,NormAdm(n,U,m,g),TargetIsoType(n,U,m,g,tab,root,aligned,d,hp,hr),r6,a8_vd => r7 =>
                with_split_copies(8n,28n,NormAdm(n,U,m,g),TargetIsoType(n,U,m,g,tab,root,aligned,d,hp,hr),r7,a8_vt => r8 =>
                  with_split_copies(14n,14n,NormAdm(n,U,m,g),TargetIsoType(n,U,m,g,tab,root,aligned,d,hp,hr),r8,a14_hd => a14_dr =>
                    target_iso_go(n,U,m,g,tab,root,aligned,
                      a4_hl,a4_hr,a4_dl,a4_dr,a4_t,a8_vp,a8_vd,a8_vt,a14_hd,a14_dr,
                      model1,model2,comm_ws,d,hp,hr))))))))))

# Inherited inclusion isomorphism (Normalization.lean: SpanModel.inheritedIso).
def box_link_code(-K: Data) -> Iso.Code<K,Vertex.Box<K>>:
  Iso.Code{x => by => {by == Vertex.Box{x} : Vertex.Box<K>}}

def box_link_ends_forth(-A: Data, -B: Data, -K: Data, +r: Raw.Code<A,B,K>, +x: K) ->
    Ends.Ends<A,B,K,Vertex.Box<K>,r,Arrow.wrap_span(A,B,K,r),x,Vertex.Box{x}>:
  match r:
    case Raw.Code{Fn.Code{rs},Fn.Code{rt}}:
      Ends.Ends{{==},{==}}

def box_link_ends_back(-A: Data, -B: Data, -K: Data, +r: Raw.Code<A,B,K>, +by: Vertex.Box<K>) ->
    Ends.Ends<A,B,K,Vertex.Box<K>,r,Arrow.wrap_span(A,B,K,r),Vertex.unbox(K,by),by>:
  match r by:
    case Raw.Code{Fn.Code{rs},Fn.Code{rt}} Vertex.Box{x}:
      Ends.Ends{{==},{==}}

def box_unbox_eq(-K: Data, +by: Vertex.Box<K>) -> {by == Vertex.Box{Vertex.unbox(K,by)} : Vertex.Box<K>}:
  match by:
    case Vertex.Box{x}: {==}

def box_link_out(-A: Data, -B: Data, -K: Data, -J: Data,
    -r: Raw.Code<A,B,K>, +gk: Fn.Code<K,J>,
    +x1: K, +x2: K, +by1: Vertex.Box<K>, +by2: Vertex.Box<K>,
    same: Key.Same(K,J,gk,x1,x2),
    rel1: Iso.Rel<A,B,K,Vertex.Box<K>,r,Arrow.wrap_span(A,B,K,r),box_link_code(K),x1,by1>,
    rel2: Iso.Rel<A,B,K,Vertex.Box<K>,r,Arrow.wrap_span(A,B,K,r),box_link_code(K),x2,by2>) ->
    Key.Same(Vertex.Box<K>,Vertex.Box<J>,Arrow.wrap_key(K,J,gk),by1,by2):
  match gk:
    case Fn.Code{fk}:
      match rel1 rel2:
        case Iso.Rel{Iso.Witness{eb1},ends1} Iso.Rel{Iso.Witness{eb2},ends2}:
          +k1: {Vertex.Box{fk(Vertex.unbox(K,by1))} == Vertex.Box{fk(x1)} : Vertex.Box<J>} =
            Equal.cong(Vertex.Box<K>,Vertex.Box<J>,z => Vertex.Box{fk(Vertex.unbox(K,z))},
              by1,Vertex.Box{x1},eb1)
          +k2: {Vertex.Box{fk(Vertex.unbox(K,by2))} == Vertex.Box{fk(x2)} : Vertex.Box<J>} =
            Equal.cong(Vertex.Box<K>,Vertex.Box<J>,z => Vertex.Box{fk(Vertex.unbox(K,z))},
              by2,Vertex.Box{x2},eb2)
          Equal.trans(Vertex.Box<J>,
            Vertex.Box{fk(Vertex.unbox(K,by1))},Vertex.Box{fk(x1)},Vertex.Box{fk(Vertex.unbox(K,by2))},
            k1,
            Equal.trans(Vertex.Box<J>,
              Vertex.Box{fk(x1)},Vertex.Box{fk(x2)},Vertex.Box{fk(Vertex.unbox(K,by2))},
              Equal.cong(J,Vertex.Box<J>,z => Vertex.Box{z},fk(x1),fk(x2),same),
              Equal.sym(Vertex.Box<J>,Vertex.Box{fk(Vertex.unbox(K,by2))},Vertex.Box{fk(x2)},k2)))

def box_link_into(-A: Data, -B: Data, -K: Data, -J: Data,
    -r: Raw.Code<A,B,K>, +gk: Fn.Code<K,J>,
    +x1: K, +x2: K, +by1: Vertex.Box<K>, +by2: Vertex.Box<K>,
    same: Key.Same(Vertex.Box<K>,Vertex.Box<J>,Arrow.wrap_key(K,J,gk),by1,by2),
    rel1: Iso.Rel<A,B,K,Vertex.Box<K>,r,Arrow.wrap_span(A,B,K,r),box_link_code(K),x1,by1>,
    rel2: Iso.Rel<A,B,K,Vertex.Box<K>,r,Arrow.wrap_span(A,B,K,r),box_link_code(K),x2,by2>) ->
    Key.Same(K,J,gk,x1,x2):
  match gk:
    case Fn.Code{fk}:
      match rel1 rel2:
        case Iso.Rel{Iso.Witness{eb1},ends1} Iso.Rel{Iso.Witness{eb2},ends2}:
          +u1: {fk(x1) == fk(Vertex.unbox(K,by1)) : J} =
            Equal.sym(J,fk(Vertex.unbox(K,by1)),fk(x1),
              Equal.cong(Vertex.Box<K>,J,z => fk(Vertex.unbox(K,z)),by1,Vertex.Box{x1},eb1))
          +u2: {fk(Vertex.unbox(K,by2)) == fk(x2) : J} =
            Equal.cong(Vertex.Box<K>,J,z => fk(Vertex.unbox(K,z)),by2,Vertex.Box{x2},eb2)
          +um: {fk(Vertex.unbox(K,by1)) == fk(Vertex.unbox(K,by2)) : J} =
            Equal.cong(Vertex.Box<J>,J,Vertex.unbox(J),
              Vertex.Box{fk(Vertex.unbox(K,by1))},Vertex.Box{fk(Vertex.unbox(K,by2))},same)
          Equal.trans(J,fk(x1),fk(Vertex.unbox(K,by1)),fk(x2),u1,
            Equal.trans(J,fk(Vertex.unbox(K,by1)),fk(Vertex.unbox(K,by2)),fk(x2),um,u2))

def box_link_iso(-A: Data, -B: Data, -K: Data, -J: Data,
    +r: Raw.Code<A,B,K>, +gk: Fn.Code<K,J>) ->
    Iso.Iso<A,B,K,Vertex.Box<K>,J,Vertex.Box<J>,r,Arrow.wrap_span(A,B,K,r),gk,Arrow.wrap_key(K,J,gk)>:
  Iso.Iso{
    box_link_code(K),
    x1 => x2 =>
      (Vertex.Box{x1},(Vertex.Box{x2},
        (Iso.Rel{Iso.Witness{{==}},box_link_ends_forth(A,B,K,r,x1)},
         Iso.Rel{Iso.Witness{{==}},box_link_ends_forth(A,B,K,r,x2)}))),
    by1 => by2 =>
      (Vertex.unbox(K,by1),(Vertex.unbox(K,by2),
        (Iso.Rel{Iso.Witness{box_unbox_eq(K,by1)},box_link_ends_back(A,B,K,r,by1)},
         Iso.Rel{Iso.Witness{box_unbox_eq(K,by2)},box_link_ends_back(A,B,K,r,by2)}))),
    x1 => x2 => by1 => by2 => same => rel1 => rel2 =>
      box_link_out(A,B,K,J,r,gk,x1,x2,by1,by2,same,rel1,rel2),
    x1 => x2 => by1 => by2 => same => rel1 => rel2 =>
      box_link_into(A,B,K,J,r,gk,x1,x2,by1,by2,same,rel1,rel2)
  }

def g_holds_inclusion(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    model: Bridge.LocalIsModel(n,U,m,g),
    +d: Index.At(n), +sbox: FamOcc.SelectedBox<Index.At(n),Core.row_fn(n,m),d>) ->
    FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
      Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),
      g,Bridge.local_formula(n,m,LocalId.Inclusion{d,sbox})):
  Bridge.local_holds_at(n,U,m,g,model,LocalId.Inclusion{d,sbox})

def g_reflect_inclusion(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +d: Index.At(n), +sbox: FamOcc.SelectedBox<Index.At(n),Core.row_fn(n,m),d>,
    +target: Arrow.Code<U>,
    +edge_at: GraphEdgeAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
      g,FamOcc.Inclusion{d,sbox},target),
    holds: FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
      Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),
      g,Bridge.local_formula(n,m,LocalId.Inclusion{d,sbox}))) ->
    Bridge.ArrowInclusion(U,target):
  Bridge.reflect_inclusion(U,
    Graph.compose(Arity.Unary,Unit,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      Vertex.Code<U>,Arrow.Code<U>,
      SchemaArrow.inclusion(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,
        Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Builtins.code(),
        LocalBank.role_graph(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m)),
        FamOcc.Inclusion{d,sbox}),
      g),
    target,
    compose_unary_edge_at(n,U,m,g,
      SchemaArrow.inclusion(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,
        Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Builtins.code(),
        LocalBank.role_graph(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m)),
        FamOcc.Inclusion{d,sbox}),
      FamOcc.Inclusion{d,sbox},target,{==},edge_at),
    holds)

def incl_src_aligned(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    +d: Index.At(n), +e: Index.At(n),
    +he: {Core.row_super(n,m,d) == Some{e} : Maybe<&2,Index.At(n)>}) ->
    {Arrow.source(U,tab_inclusion_arrow(n,U,tab,d)) ==
     Structural.head_at(n,U,normalize_code(n,U,tab,root),d) : Vertex.Code<U>}:
  Equal.trans(Vertex.Code<U>,
    Arrow.source(U,tab_inclusion_arrow(n,U,tab,d)),
    tab_head(n,U,tab,d),
    Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
    active_incl_src(n,U,m,g,tab,d,e,slot_incl(n,U,m,g,tab,d,table_aligned_at(n,U,m,g,tab,aligned,d)),he),
    Equal.sym(Vertex.Code<U>,
      Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
      tab_head(n,U,tab,d),
      normalize_head_eq(n,U,tab,root,d)))

def incl_tgt_aligned(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    +d: Index.At(n), +e: Index.At(n),
    +he: {Core.row_super(n,m,d) == Some{e} : Maybe<&2,Index.At(n)>}) ->
    {Arrow.target(U,tab_inclusion_arrow(n,U,tab,d)) ==
     Structural.head_at(n,U,normalize_code(n,U,tab,root),e) : Vertex.Code<U>}:
  Equal.trans(Vertex.Code<U>,
    Arrow.target(U,tab_inclusion_arrow(n,U,tab,d)),
    tab_head(n,U,tab,e),
    Structural.head_at(n,U,normalize_code(n,U,tab,root),e),
    active_incl_tgt(n,U,m,g,tab,d,e,slot_incl(n,U,m,g,tab,d,table_aligned_at(n,U,m,g,tab,aligned,d)),he),
    Equal.sym(Vertex.Code<U>,
      Structural.head_at(n,U,normalize_code(n,U,tab,root),e),
      tab_head(n,U,tab,e),
      normalize_head_eq(n,U,tab,root,e)))

def inherited_iso_chain(-U: Data, -A: Data, -B: Data, -H: Data, -I: Data,
    +q: Raw.Code<A,B,H>, +fi: Fn.Code<H,I>, +fa: Fn.Code<A,U>, +fb: Fn.Code<B,U>,
    live1: Raw.Valid(A,B,H,q),
    live2: Raw.Valid(A,B,H,q),
    slive1: Fn.Realizes(H,A,Raw.source(A,B,H,q)),
    resp1: Key.Respect(A,B,H,I,q,fi),
    inc1: LawInclusion.Inclusion(U,A,B,H,I,q,fi,fa,fb),
    slive2: Fn.Realizes(H,A,Raw.source(A,B,H,q)),
    resp2: Key.Respect(A,B,H,I,q,fi),
    inc2: LawInclusion.Inclusion(U,A,B,H,I,q,fi,fa,fb),
    inc3: LawInclusion.Inclusion(U,A,B,H,I,q,fi,fa,fb),
    inc4: LawInclusion.Inclusion(U,A,B,H,I,q,fi,fa,fb),
    inj1: Ambient.Injective(B,U,fb),
    inj2: Ambient.Injective(B,U,fb),
    resp3: Key.Respect(A,B,H,I,q,fi),
    slive3: Fn.Realizes(H,A,Raw.source(A,B,H,q)),
    inc5: LawInclusion.Inclusion(U,A,B,H,I,q,fi,fa,fb)) ->
    Iso.Iso<A,B,
      H,Vertex.Box<InclNorm.Link<U,A,B,fa,fb>>,
      I,Vertex.Box<Pair.LinkPair<A,B>>,
      q,Arrow.wrap_span(A,B,InclNorm.Link<U,A,B,fa,fb>,InclNorm.span(U,A,B,fa,fb)),
      fi,Arrow.wrap_key(InclNorm.Link<U,A,B,fa,fb>,Pair.LinkPair<A,B>,InclNorm.key(U,A,B,fa,fb))>:
  Iso.trans(A,B,
    H,InclNorm.Link<U,A,B,fa,fb>,Vertex.Box<InclNorm.Link<U,A,B,fa,fb>>,
    I,Pair.LinkPair<A,B>,Vertex.Box<Pair.LinkPair<A,B>>,
    q,InclNorm.span(U,A,B,fa,fb),Arrow.wrap_span(A,B,InclNorm.Link<U,A,B,fa,fb>,InclNorm.span(U,A,B,fa,fb)),
    fi,InclNorm.key(U,A,B,fa,fb),Arrow.wrap_key(InclNorm.Link<U,A,B,fa,fb>,Pair.LinkPair<A,B>,InclNorm.key(U,A,B,fa,fb)),
    InclNorm.normalize(U,A,B,H,I,q,fi,fa,fb,
      InclNorm.Inputs{
        live1,live2,
        LawInclusion.to_literal(U,A,B,H,I,q,fi,fa,fb,slive1,resp1,inc1),
        LawInclusion.to_literal(U,A,B,H,I,q,fi,fa,fb,slive2,resp2,inc2),
        inc3,inc4,inj1,inj2,resp3,
        LawInclusion.to_single(U,A,B,H,I,q,fi,fa,fb,slive3,inc5)
      }),
    box_link_iso(A,B,InclNorm.Link<U,A,B,fa,fb>,Pair.LinkPair<A,B>,
      InclNorm.span(U,A,B,fa,fb),InclNorm.key(U,A,B,fa,fb)))

def inherited_iso(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    adms: Structural.Copies(12n,NormAdm(n,U,m,g)),
    models: Structural.Copies(5n,Bridge.LocalIsModel(n,U,m,g)),
    +d: Index.At(n), +e: Index.At(n),
    +he: {Core.row_super(n,m,d) == Some{e} : Maybe<&2,Index.At(n)>}) ->
    Iso.Iso<
      Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d)),
      Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),e)),
      Arrow.Head(U,tab_inclusion_arrow(n,U,tab,d)),
      Vertex.Box<InclNorm.Link<U,
        Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d)),
        Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),e)),
        Vertex.embedding(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d)),
        Vertex.embedding(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),e))>>,
      Arrow.Identity(U,tab_inclusion_arrow(n,U,tab,d)),
      Vertex.Box<Pair.LinkPair<
        Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d)),
        Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),e))>>,
      cast_span(U,tab_inclusion_arrow(n,U,tab,d),
        Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
        Structural.head_at(n,U,normalize_code(n,U,tab,root),e),
        incl_src_aligned(n,U,m,g,tab,root,aligned,d,e,he),
        incl_tgt_aligned(n,U,m,g,tab,root,aligned,d,e,he)),
      Arrow.wrap_span(
        Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d)),
        Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),e)),
        InclNorm.Link<U,
          Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d)),
          Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),e)),
          Vertex.embedding(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d)),
          Vertex.embedding(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),e))>,
        InclNorm.span(U,
          Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d)),
          Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),e)),
          Vertex.embedding(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d)),
          Vertex.embedding(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),e)))),
      Arrow.key(U,tab_inclusion_arrow(n,U,tab,d)),
      Arrow.wrap_key(
        InclNorm.Link<U,
          Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d)),
          Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),e)),
          Vertex.embedding(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d)),
          Vertex.embedding(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),e))>,
        Pair.LinkPair<
          Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d)),
          Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),e))>,
        InclNorm.key(U,
          Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d)),
          Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),e)),
          Vertex.embedding(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d)),
          Vertex.embedding(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),e))))>:
  match adms:
    case (a1,(a2,(a3,(a4,(a5,(a6,(a7,(a8,(a9,(a10,(ve1,(ve2,ar)))))))))))):
      match models:
        case (m1,(m2,(m3,(m4,(m5,mr))))):
          +s: Structural.Configuration<n,U> = normalize_code(n,U,tab,root)
          +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
          +ve: Vertex.Code<U> = Structural.head_at(n,U,s,e)
          +i_arr: Arrow.Code<U> = tab_inclusion_arrow(n,U,tab,d)
          +isrc: {Arrow.source(U,i_arr) == vd : Vertex.Code<U>} = incl_src_aligned(n,U,m,g,tab,root,aligned,d,e,he)
          +itgt: {Arrow.target(U,i_arr) == ve : Vertex.Code<U>} = incl_tgt_aligned(n,U,m,g,tab,root,aligned,d,e,he)
          +sbox: FamOcc.SelectedBox<Index.At(n),Core.row_fn(n,m),d> =
            FamOcc.SelectedBox{Bridge.make_head_selected_opt(n,m,d,e,Core.row_super(n,m,d),he)}
          +ie_at: GraphEdgeAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
              g,FamOcc.Inclusion{d,sbox},i_arr) =
            active_incl_edge(n,U,m,g,tab,d,e,slot_incl(n,U,m,g,tab,d,table_aligned_at(n,U,m,g,tab,aligned,d)),he)
          inherited_iso_chain(U,
            Vertex.Carrier(U,vd),Vertex.Carrier(U,ve),
            Arrow.Head(U,i_arr),Arrow.Identity(U,i_arr),
            cast_span(U,i_arr,vd,ve,isrc,itgt),Arrow.key(U,i_arr),
            Vertex.embedding(U,vd),Vertex.embedding(U,ve),
            cast_span_raw_valid(U,i_arr,vd,ve,isrc,itgt,tab_inclusion_arrow_valid(n,U,m,g,tab,aligned,d,e,he,a1)),
            cast_span_raw_valid(U,i_arr,vd,ve,isrc,itgt,tab_inclusion_arrow_valid(n,U,m,g,tab,aligned,d,e,he,a3)),
            cast_span_source_live(U,i_arr,vd,ve,isrc,itgt,tab_inclusion_arrow_valid(n,U,m,g,tab,aligned,d,e,he,a5)),
            cast_span_respect(U,i_arr,vd,ve,isrc,itgt,tab_inclusion_arrow_valid(n,U,m,g,tab,aligned,d,e,he,a6)),
            cast_span_inclusion(U,i_arr,vd,ve,isrc,itgt,
              g_reflect_inclusion(n,U,m,g,d,sbox,i_arr,ie_at,g_holds_inclusion(n,U,m,g,m1,d,sbox))),
            cast_span_source_live(U,i_arr,vd,ve,isrc,itgt,tab_inclusion_arrow_valid(n,U,m,g,tab,aligned,d,e,he,a7)),
            cast_span_respect(U,i_arr,vd,ve,isrc,itgt,tab_inclusion_arrow_valid(n,U,m,g,tab,aligned,d,e,he,a8)),
            cast_span_inclusion(U,i_arr,vd,ve,isrc,itgt,
              g_reflect_inclusion(n,U,m,g,d,sbox,i_arr,ie_at,g_holds_inclusion(n,U,m,g,m2,d,sbox))),
            cast_span_inclusion(U,i_arr,vd,ve,isrc,itgt,
              g_reflect_inclusion(n,U,m,g,d,sbox,i_arr,ie_at,g_holds_inclusion(n,U,m,g,m3,d,sbox))),
            cast_span_inclusion(U,i_arr,vd,ve,isrc,itgt,
              g_reflect_inclusion(n,U,m,g,d,sbox,i_arr,ie_at,g_holds_inclusion(n,U,m,g,m4,d,sbox))),
            Interpret.vertex_inj(U,ve,normalize_admitted(n,U,m,g,tab,root,aligned,ve1)(e)),
            Interpret.vertex_inj(U,ve,normalize_admitted(n,U,m,g,tab,root,aligned,ve2)(e)),
            cast_span_respect(U,i_arr,vd,ve,isrc,itgt,tab_inclusion_arrow_valid(n,U,m,g,tab,aligned,d,e,he,a9)),
            cast_span_source_live(U,i_arr,vd,ve,isrc,itgt,tab_inclusion_arrow_valid(n,U,m,g,tab,aligned,d,e,he,a10)),
            cast_span_inclusion(U,i_arr,vd,ve,isrc,itgt,
              g_reflect_inclusion(n,U,m,g,d,sbox,i_arr,ie_at,g_holds_inclusion(n,U,m,g,m5,d,sbox))))

# Reflection helpers for local_conditions: Inherits, Parents, References, Keys, Multiplicities.
def g_holds_mult(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    model: Bridge.LocalIsModel(n,U,m,g),
    +d: Index.At(n), +map: Family.MapBox<Index.At(n),Core.row_fn(n,m),d>) ->
    FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
      Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),
      g,Bridge.local_formula(n,m,LocalId.Multiplicity{d,map})):
  Bridge.local_holds_at(n,U,m,g,model,LocalId.Multiplicity{d,map})

def g_reflect_mult(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +d: Index.At(n), +map: Family.MapBox<Index.At(n),Core.row_fn(n,m),d>,
    +target: Arrow.Code<U>,
    +edge_at: GraphEdgeAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
      g,FamOcc.Ordinary{d,map},target),
    holds: FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
      Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),
      g,Bridge.local_formula(n,m,LocalId.Multiplicity{d,map}))) ->
    Bridge.ArrowTargetMult(U,LocalBank.map_range(Index.At(n),Core.row_fn(n,m),d,map),target):
  Bridge.reflect_target_mult(U,LocalBank.map_range(Index.At(n),Core.row_fn(n,m),d,map),
    Graph.compose(Arity.Unary,Unit,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      Vertex.Code<U>,Arrow.Code<U>,
      SchemaArrow.binding(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
        LocalBank.role_graph(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m)),
        FamOcc.Ordinary{d,map}),
      g),
    target,
    compose_unary_edge_at(n,U,m,g,
      SchemaArrow.binding(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
        LocalBank.role_graph(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m)),
        FamOcc.Ordinary{d,map}),
      FamOcc.Ordinary{d,map},target,{==},edge_at),
    holds)

def normalize_inherits(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    model: Bridge.LocalIsModel(n,U,m,g)) ->
    Structural.Inherits(n,U,m,normalize_code(n,U,tab,root)):
  d => e => he_in => xu => hx =>
    +he: {Core.row_super(n,m,d) == Some{e} : Maybe<&2,Index.At(n)>} = he_in
    +s: Structural.Configuration<n,U> = normalize_code(n,U,tab,root)
    +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
    +ve: Vertex.Code<U> = Structural.head_at(n,U,s,e)
    +i_arr: Arrow.Code<U> = tab_inclusion_arrow(n,U,tab,d)
    +isrc: {Arrow.source(U,i_arr) == vd : Vertex.Code<U>} = incl_src_aligned(n,U,m,g,tab,root,aligned,d,e,he)
    +itgt: {Arrow.target(U,i_arr) == ve : Vertex.Code<U>} = incl_tgt_aligned(n,U,m,g,tab,root,aligned,d,e,he)
    +sbox: FamOcc.SelectedBox<Index.At(n),Core.row_fn(n,m),d> =
      FamOcc.SelectedBox{Bridge.make_head_selected_opt(n,m,d,e,Core.row_super(n,m,d),he)}
    +ie_at: GraphEdgeAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
        g,FamOcc.Inclusion{d,sbox},i_arr) =
      active_incl_edge(n,U,m,g,tab,d,e,slot_incl(n,U,m,g,tab,d,table_aligned_at(n,U,m,g,tab,aligned,d)),he)
    Interpret.inclusion_arrow_to_subset(U,vd,ve,
      Arrow.Head(U,i_arr),Arrow.Identity(U,i_arr),
      cast_span(U,i_arr,vd,ve,isrc,itgt),Arrow.key(U,i_arr),
      cast_span_inclusion(U,i_arr,vd,ve,isrc,itgt,
        g_reflect_inclusion(n,U,m,g,d,sbox,i_arr,ie_at,g_holds_inclusion(n,U,m,g,model,d,sbox))),
      xu,hx)

def transport_one_paired(-A: Data, -B: Data, -H1: Data, -H2: Data, -I1: Data, -I2: Data,
    +q1: Raw.Code<A,B,H1>, +q2: Raw.Code<A,B,H2>,
    +k1: Fn.Code<H1,I1>, +k2: Fn.Code<H2,I2>,
    source_live1: Fn.Realizes(H1,A,Raw.source(A,B,H1,q1)),
    iso1: Iso.Iso<A,B,H1,H2,I1,I2,q1,q2,k1,k2>,
    iso2: Iso.Iso<A,B,H1,H2,I1,I2,q1,q2,k1,k2>,
    one1: Multiplicity.TargetMultiplicity(A,B,H1,I1,q1,k1,Defaults.one()),
    one2: Multiplicity.TargetMultiplicity(A,B,H1,I1,q1,k1,Defaults.one())) ->
    Multiplicity.TargetMultiplicity(A,B,H2,I2,q2,k2,Defaults.one()):
  OneSpan.of_total_single(A,B,H2,I2,q2,k2,
    IsoUnary.total_forward(A,B,H1,H2,I1,I2,q1,q2,k1,k2,iso1,
      OneSpan.to_total(A,B,H1,I1,q1,k1,one1)),
    IsoUnary.single_forward(A,B,H1,H2,I1,I2,q1,q2,k1,k2,iso2,
      OneSpan.to_single(A,B,H1,I1,q1,k1,source_live1,one2)))

def normalize_parents_go(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    adm_live: NormAdm(n,U,m,g),
    adms_p1: Structural.Copies(42n,NormAdm(n,U,m,g)),
    adms_p2: Structural.Copies(42n,NormAdm(n,U,m,g)),
    models: Structural.Copies(4n,Bridge.LocalIsModel(n,U,m,g)),
    iw1: LocalInverseWitnesses(n,U,m,g),
    iw2: LocalInverseWitnesses(n,U,m,g)) ->
    Structural.Parents(n,U,m,normalize_code(n,U,tab,root)):
  match models:
    case (mp1,(mp2,(mm1,(mm2,mr)))):
      d => p => hp_in => xu => hx =>
        +hp: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>} = hp_in
        +hpres: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool} =
          Bridge.parent_some_present(n,Core.row_parent(n,m,d),p,hp)
        +s: Structural.Configuration<n,U> = normalize_code(n,U,tab,root)
        +pos: Index.At(n) = Interpret.parent_or_self(n,m,d)
        +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
        +vp: Vertex.Code<U> = Structural.head_at(n,U,s,pos)
        +p_arr: Arrow.Code<U> = tab_parent_arrow(n,U,tab,d)
        +psrc: {Arrow.source(U,p_arr) == vd : Vertex.Code<U>} = parent_src_aligned(n,U,m,g,tab,root,aligned,d,hpres)
        +ptgt: {Arrow.target(U,p_arr) == vp : Vertex.Code<U>} = parent_tgt_aligned(n,U,m,g,tab,root,aligned,d,hpres)
        +map: Family.MapBox<Index.At(n),Core.row_fn(n,m),d> =
          Family.MapBox{Slots.ParentMap{LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hpres)}}
        +pe_at: GraphEdgeAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
            g,FamOcc.Ordinary{d,map},p_arr) =
          active_parent_edge(n,U,m,g,tab,d,slot_head(n,U,m,g,tab,d,table_aligned_at(n,U,m,g,tab,aligned,d)),hpres)
        Interpret.parent_one_to(n,U,m,s,
          normalize_typed(n,U,m,g,tab,root,aligned),
          normalize_typed(n,U,m,g,tab,root,aligned),
          d,p,hp,
          transport_one_paired(
            Vertex.Carrier(U,vd),Vertex.Carrier(U,vp),
            Arrow.Head(U,p_arr),
            Vertex.Box<Interpret.RestrictedLink<U,vp,vd,Structural.contains_at(n,U,s,d)>>,
            Arrow.Identity(U,p_arr),
            Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>>,
            cast_span(U,p_arr,vd,vp,psrc,ptgt),
            Arrow.span(U,Interpret.parent_arrow(n,U,m,s,d)),
            Arrow.key(U,p_arr),
            Arrow.key(U,Interpret.parent_arrow(n,U,m,s,d)),
            cast_span_source_live(U,p_arr,vd,vp,psrc,ptgt,
              tab_parent_arrow_valid(n,U,m,g,tab,aligned,d,hpres,adm_live)),
            parent_iso(n,U,m,g,tab,root,aligned,adms_p1,mp1,iw1,d,hpres),
            parent_iso(n,U,m,g,tab,root,aligned,adms_p2,mp2,iw2,d,hpres),
            cast_span_mult(U,p_arr,vd,vp,psrc,ptgt,Defaults.one(),
              g_reflect_mult(n,U,m,g,d,map,p_arr,pe_at,g_holds_mult(n,U,m,g,mm1,d,map))),
            cast_span_mult(U,p_arr,vd,vp,psrc,ptgt,Defaults.one(),
              g_reflect_mult(n,U,m,g,d,map,p_arr,pe_at,g_holds_mult(n,U,m,g,mm2,d,map)))),
          xu,hx)

def normalize_parents(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    adms: Structural.Copies(85n,NormAdm(n,U,m,g)),
    models: Structural.Copies(4n,Bridge.LocalIsModel(n,U,m,g)),
    iw1: LocalInverseWitnesses(n,U,m,g),
    iw2: LocalInverseWitnesses(n,U,m,g)) ->
    Structural.Parents(n,U,m,normalize_code(n,U,tab,root)):
  match adms:
    case (a_live,a84):
      with_split_copies(42n,42n,NormAdm(n,U,m,g),
        Structural.Parents(n,U,m,normalize_code(n,U,tab,root)),
        a84,
        a42_1 => a42_2 =>
          normalize_parents_go(n,U,m,g,tab,root,aligned,a_live,a42_1,a42_2,models,iw1,iw2))

def normalize_parents_copies(+k: Nat, +n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    adms: Structural.Copies(nat_mul(k,85n),NormAdm(n,U,m,g)),
    models: Structural.Copies(nat_mul(k,4n),Bridge.LocalIsModel(n,U,m,g)),
    iws1: Structural.Copies(k,LocalInverseWitnesses(n,U,m,g)),
    iws2: Structural.Copies(k,LocalInverseWitnesses(n,U,m,g))) ->
    Structural.Copies(k,Structural.Parents(n,U,m,normalize_code(n,U,tab,root))):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match iws1:
        case (iw1,iw1_rest):
          match iws2:
            case (iw2,iw2_rest):
              with_split_copies(85n,nat_mul(p,85n),NormAdm(n,U,m,g),
                Structural.Copies(1n+p,Structural.Parents(n,U,m,normalize_code(n,U,tab,root))),
                adms,
                a85 => a_rest =>
                  with_split_copies(4n,nat_mul(p,4n),Bridge.LocalIsModel(n,U,m,g),
                    Structural.Copies(1n+p,Structural.Parents(n,U,m,normalize_code(n,U,tab,root))),
                    models,
                    m4 => m_rest =>
                      (normalize_parents(n,U,m,g,tab,root,aligned,a85,m4,iw1,iw2),
                       normalize_parents_copies(p,n,U,m,g,tab,root,aligned,a_rest,m_rest,iw1_rest,iw2_rest))))

def normalize_references_go(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    adm_l1: NormAdm(n,U,m,g), adm_l2: NormAdm(n,U,m,g),
    adms_d1: Structural.Copies(14n,NormAdm(n,U,m,g)),
    adms_d2: Structural.Copies(14n,NormAdm(n,U,m,g)),
    models: Structural.Copies(4n,Bridge.LocalIsModel(n,U,m,g))) ->
    Structural.References(n,U,m,normalize_code(n,U,tab,root)):
  match models:
    case (md1,(md2,(mm1,(mm2,mr)))):
      d => t => ht_in => xu => hx =>
        +ht: {Core.row_target(n,m,d) == Some{t} : Maybe<&2,Index.At(n)>} = ht_in
        +href: {ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))) == True{} : Bool} =
          Bridge.ref_target_some_reference(n,Core.row_ref(n,m,d),t,ht)
        +s: Structural.Configuration<n,U> = normalize_code(n,U,tab,root)
        +tos: Index.At(n) = Interpret.target_or_self(n,m,d)
        +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
        +vt: Vertex.Code<U> = Structural.head_at(n,U,s,tos)
        +d_arr: Arrow.Code<U> = tab_deref_arrow(n,U,tab,d)
        +dsrc: {Arrow.source(U,d_arr) == vd : Vertex.Code<U>} = deref_src_aligned(n,U,m,g,tab,root,aligned,d)
        +dtgt: {Arrow.target(U,d_arr) == vt : Vertex.Code<U>} = deref_tgt_aligned(n,U,m,g,tab,root,aligned,d)
        +en_r: Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)))) =
          LocalId.to_enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),href)
        +map: Family.MapBox<Index.At(n),Core.row_fn(n,m),d> =
          Family.MapBox{Slots.DereferenceMap{en_r}}
        +de_at: GraphEdgeAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
            g,FamOcc.Ordinary{d,map},d_arr) =
          active_deref_edge_en(n,U,m,g,tab,d,slot_deref(n,U,m,g,tab,d,table_aligned_at(n,U,m,g,tab,aligned,d)),en_r)
        Interpret.deref_one_to(n,U,m,s,
          normalize_typed(n,U,m,g,tab,root,aligned),
          normalize_typed(n,U,m,g,tab,root,aligned),
          d,t,ht,
          transport_one_paired(
            Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
            Arrow.Head(U,d_arr),
            Vertex.Box<Interpret.RestrictedLink<U,vd,vt,Structural.deref_at(n,U,s,d)>>,
            Arrow.Identity(U,d_arr),
            Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>>,
            cast_span(U,d_arr,vd,vt,dsrc,dtgt),
            Arrow.span(U,Interpret.deref_arrow(n,U,m,s,d)),
            Arrow.key(U,d_arr),
            Arrow.key(U,Interpret.deref_arrow(n,U,m,s,d)),
            cast_span_source_live(U,d_arr,vd,vt,dsrc,dtgt,
              tab_deref_arrow_valid(n,U,m,g,tab,aligned,d,adm_l1,adm_l2)),
            deref_iso(n,U,m,g,tab,root,aligned,adms_d1,md1,d),
            deref_iso(n,U,m,g,tab,root,aligned,adms_d2,md2,d),
            cast_span_mult(U,d_arr,vd,vt,dsrc,dtgt,Defaults.one(),
              g_reflect_mult(n,U,m,g,d,map,d_arr,de_at,g_holds_mult(n,U,m,g,mm1,d,map))),
            cast_span_mult(U,d_arr,vd,vt,dsrc,dtgt,Defaults.one(),
              g_reflect_mult(n,U,m,g,d,map,d_arr,de_at,g_holds_mult(n,U,m,g,mm2,d,map)))),
          xu,hx)

def normalize_references(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    adms: Structural.Copies(30n,NormAdm(n,U,m,g)),
    models: Structural.Copies(4n,Bridge.LocalIsModel(n,U,m,g))) ->
    Structural.References(n,U,m,normalize_code(n,U,tab,root)):
  match adms:
    case (al1,(al2,a28)):
      with_split_copies(14n,14n,NormAdm(n,U,m,g),
        Structural.References(n,U,m,normalize_code(n,U,tab,root)),
        a28,
        a14_1 => a14_2 =>
          normalize_references_go(n,U,m,g,tab,root,aligned,al1,al2,a14_1,a14_2,models))

def normalize_references_copies(+k: Nat, +n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    adms: Structural.Copies(nat_mul(k,30n),NormAdm(n,U,m,g)),
    models: Structural.Copies(nat_mul(k,4n),Bridge.LocalIsModel(n,U,m,g))) ->
    Structural.Copies(k,Structural.References(n,U,m,normalize_code(n,U,tab,root))):
  match k:
    case 0n: Unit{}
    case 1n+p:
      with_split_copies(30n,nat_mul(p,30n),NormAdm(n,U,m,g),
        Structural.Copies(1n+p,Structural.References(n,U,m,normalize_code(n,U,tab,root))),
        adms,
        a30 => a_rest =>
          with_split_copies(4n,nat_mul(p,4n),Bridge.LocalIsModel(n,U,m,g),
            Structural.Copies(1n+p,Structural.References(n,U,m,normalize_code(n,U,tab,root))),
            models,
            m4 => m_rest =>
              (normalize_references(n,U,m,g,tab,root,aligned,a30,m4),
               normalize_references_copies(p,n,U,m,g,tab,root,aligned,a_rest,m_rest))))

# LiteralKey reflection on g and bag-key transport to Interpret.key_packet.
def arrow_to_packet_edge_gen(-U: Data, +s0: Vertex.Code<U>, +t0: Vertex.Code<U>,
    +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>,
    -H: Data, -I: Data,
    +q: Raw.Code<Vertex.Carrier(U,s0),Vertex.Carrier(U,t0),H>,
    +k: Fn.Code<H,I>,
    +src_eq: {s0 == s_v : Vertex.Code<U>},
    +tgt_eq: {t0 == t_v : Vertex.Code<U>}) -> Packet.Edge<U,s_v,t_v>:
  %src_eq : Packet.Edge<U,_,t_v>
  %tgt_eq : Packet.Edge<U,s0,_>
  Packet.Edge{H,I,q,k}

def arrow_to_packet_edge(-U: Data, +arrow: Arrow.Code<U>,
    +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>,
    +src_eq: {Arrow.source(U,arrow) == s_v : Vertex.Code<U>},
    +tgt_eq: {Arrow.target(U,arrow) == t_v : Vertex.Code<U>}) -> Packet.Edge<U,s_v,t_v>:
  match arrow:
    case Arrow.Code{s0,t0,H,I,q,k}:
      arrow_to_packet_edge_gen(U,s0,t0,s_v,t_v,H,I,q,k,src_eq,tgt_eq)

def arrow_to_packet_edge_eq_gen(-U: Data, +s0: Vertex.Code<U>, +t0: Vertex.Code<U>,
    +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>,
    -H: Data, -I: Data,
    +q: Raw.Code<Vertex.Carrier(U,s0),Vertex.Carrier(U,t0),H>,
    +k: Fn.Code<H,I>,
    +src_eq: {s0 == s_v : Vertex.Code<U>},
    +tgt_eq: {t0 == t_v : Vertex.Code<U>}) ->
    {Packet.edge(U,s_v,t_v,arrow_to_packet_edge_gen(U,s0,t0,s_v,t_v,H,I,q,k,src_eq,tgt_eq)) ==
     Arrow.Code{s0,t0,H,I,q,k} : Arrow.Code<U>}:
  %hs@src_eq : {Packet.edge(U,_,t_v,arrow_to_packet_edge_gen(U,s0,t0,_,t_v,H,I,q,k,hs,tgt_eq)) ==
                Arrow.Code{s0,t0,H,I,q,k} : Arrow.Code<U>}
  %ht@tgt_eq : {Packet.edge(U,s0,_,arrow_to_packet_edge_gen(U,s0,t0,s0,_,H,I,q,k,{==},ht)) ==
                Arrow.Code{s0,t0,H,I,q,k} : Arrow.Code<U>}
  {==}

def arrow_to_packet_edge_eq(-U: Data, +arrow: Arrow.Code<U>,
    +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>,
    +src_eq: {Arrow.source(U,arrow) == s_v : Vertex.Code<U>},
    +tgt_eq: {Arrow.target(U,arrow) == t_v : Vertex.Code<U>}) ->
    {Packet.edge(U,s_v,t_v,arrow_to_packet_edge(U,arrow,s_v,t_v,src_eq,tgt_eq)) == arrow : Arrow.Code<U>}:
  match arrow:
    case Arrow.Code{s0,t0,H,I,q,k}:
      arrow_to_packet_edge_eq_gen(U,s0,t0,s_v,t_v,H,I,q,k,src_eq,tgt_eq)

def pair_packet_from_edges(-U: Data, +center: Vertex.Code<U>, +left: Vertex.Code<U>, +right: Vertex.Code<U>,
    +ep: Packet.Edge<U,center,left>, +ed: Packet.Edge<U,center,right>) -> Packet.FanOut<U,2n>:
  match ep ed:
    case Packet.Edge{H,I,q,fi} Packet.Edge{K,J,r,gi}:
      PairPacket.packet(U,center,left,right,H,K,I,J,q,r,fi,gi)

def key_g_same_v_step(-n: Nat, -U: Data, +m: Core.Core<n>,
    -gv: Index.At(n) -> Vertex.Code<U>,
    +d: Index.At(n),
    +hk: {FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)) == Syntax.ReferenceSet{} : Syntax.DeclKind},
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool},
    +vd: Vertex.Code<U>, +vp: Vertex.Code<U>, +vt: Vertex.Code<U>,
    +gvd: {gv(d) == vd : Vertex.Code<U>},
    +gvp: {gv(Interpret.parent_or_self(n,m,d)) == vp : Vertex.Code<U>},
    +gvt: {gv(Interpret.target_or_self(n,m,d)) == vt : Vertex.Code<U>},
    +v: Arity.Fan<Index.At(2n)>) ->
    {gv(Canonical.vertex(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),d,
       Family.ClassBox{ShapeBindings.key_vertex(Core.row_shape(n,m,d),
         LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp),
         LocalId.set_reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)),hk),v)})) ==
     Packet.fan_vertex(U,Index.At(2n),vd,PairPacket.member(U,vp,vt),v) : Vertex.Code<U>}:
  match v:
    case Arity.Center{}: gvd
    case Arity.Member{Index.ZeroIndex{}}: gvp
    case Arity.Member{Index.NextIndex{Index.ZeroIndex{}}}: gvt
    case Arity.Member{Index.NextIndex{Index.NextIndex{emp}}}:
      Index.absurd(
        {gv(Canonical.vertex(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),d,
           Family.ClassBox{ShapeBindings.key_member(Core.row_shape(n,m,d),
             LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp),
             LocalId.set_reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)),hk),
             Index.NextIndex{Index.NextIndex{emp}})})) ==
         Packet.fan_vertex(U,Index.At(2n),vd,PairPacket.member(U,vp,vt),
           Arity.Member{Index.NextIndex{Index.NextIndex{emp}}}) : Vertex.Code<U>},
        emp)

def key_g_same_e_step(-n: Nat, -U: Data, +m: Core.Core<n>,
    -ge: FamOcc.MapId<Index.At(n),Core.core_family(n,m)> -> Arrow.Code<U>,
    +d: Index.At(n),
    +hk: {FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)) == Syntax.ReferenceSet{} : Syntax.DeclKind},
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool},
    +vd: Vertex.Code<U>, +vp: Vertex.Code<U>, +vt: Vertex.Code<U>,
    +p_arr: Arrow.Code<U>, +d_arr: Arrow.Code<U>,
    -H: Data, -I: Data,
    -ps: H -> Vertex.Carrier(U,vd), -pt: H -> Vertex.Carrier(U,vp), -pk: H -> I,
    -K: Data, -J: Data,
    -ds: K -> Vertex.Carrier(U,vd), -dt: K -> Vertex.Carrier(U,vt), -dk: K -> J,
    +hep: {Arrow.Code{vd,vp,H,I,Raw.Code{Fn.Code{ps},Fn.Code{pt}},Fn.Code{pk}} == p_arr : Arrow.Code<U>},
    +hed: {Arrow.Code{vd,vt,K,J,Raw.Code{Fn.Code{ds},Fn.Code{dt}},Fn.Code{dk}} == d_arr : Arrow.Code<U>},
    +gep: {ge(FamOcc.Ordinary{d,Family.MapBox{Slots.ParentMap{LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp)}}}) == p_arr : Arrow.Code<U>},
    +ged: {ge(FamOcc.Ordinary{d,Family.MapBox{Slots.DereferenceMap{LocalId.set_reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)),hk)}}}) == d_arr : Arrow.Code<U>},
    +i: Index.At(2n)) ->
    {ge(FamOcc.Ordinary{d,Family.MapBox{ShapeBindings.key_edge(Core.row_shape(n,m,d),
       LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp),
       LocalId.set_reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)),hk),i)}}) ==
     Arrow.Code{vd,PairPacket.member(U,vp,vt,i),PairPacket.Choice(H,K,i),PairPacket.Choice(I,J,i),
       OutMembers.member(Index.At(2n),Vertex.Carrier(U,vd),Packet.Carriers(U,Index.At(2n),PairPacket.member(U,vp,vt)),
         PairPacket.Choice(H,K),PairPacket.Choice(I,J),
         PairPacket.family(U,vd,vp,vt,H,K,I,J,Raw.Code{Fn.Code{ps},Fn.Code{pt}},Raw.Code{Fn.Code{ds},Fn.Code{dt}},Fn.Code{pk},Fn.Code{dk}),i),
       OutMembers.key(Index.At(2n),Vertex.Carrier(U,vd),Packet.Carriers(U,Index.At(2n),PairPacket.member(U,vp,vt)),
         PairPacket.Choice(H,K),PairPacket.Choice(I,J),
         PairPacket.family(U,vd,vp,vt,H,K,I,J,Raw.Code{Fn.Code{ps},Fn.Code{pt}},Raw.Code{Fn.Code{ds},Fn.Code{dt}},Fn.Code{pk},Fn.Code{dk}),i)} :
     Arrow.Code<U>}:
  match i:
    case Index.ZeroIndex{}:
      Equal.trans(Arrow.Code<U>,
        ge(FamOcc.Ordinary{d,Family.MapBox{Slots.ParentMap{LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp)}}}),
        p_arr,
        Arrow.Code{vd,vp,H,I,Raw.Code{Fn.Code{ps},Fn.Code{pt}},Fn.Code{pk}},
        gep,
        Equal.sym(Arrow.Code<U>,Arrow.Code{vd,vp,H,I,Raw.Code{Fn.Code{ps},Fn.Code{pt}},Fn.Code{pk}},p_arr,hep))
    case Index.NextIndex{Index.ZeroIndex{}}:
      Equal.trans(Arrow.Code<U>,
        ge(FamOcc.Ordinary{d,Family.MapBox{Slots.DereferenceMap{LocalId.set_reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)),hk)}}}),
        d_arr,
        Arrow.Code{vd,vt,K,J,Raw.Code{Fn.Code{ds},Fn.Code{dt}},Fn.Code{dk}},
        ged,
        Equal.sym(Arrow.Code<U>,Arrow.Code{vd,vt,K,J,Raw.Code{Fn.Code{ds},Fn.Code{dt}},Fn.Code{dk}},d_arr,hed))
    case Index.NextIndex{Index.NextIndex{emp}}:
      Index.absurd(
        {ge(FamOcc.Ordinary{d,Family.MapBox{ShapeBindings.key_edge(Core.row_shape(n,m,d),
           LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp),
           LocalId.set_reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)),hk),
           Index.NextIndex{Index.NextIndex{emp}})}}) ==
         Arrow.Code{vd,PairPacket.member(U,vp,vt,Index.NextIndex{Index.NextIndex{emp}}),
           PairPacket.Choice(H,K,Index.NextIndex{Index.NextIndex{emp}}),
           PairPacket.Choice(I,J,Index.NextIndex{Index.NextIndex{emp}}),
           OutMembers.member(Index.At(2n),Vertex.Carrier(U,vd),Packet.Carriers(U,Index.At(2n),PairPacket.member(U,vp,vt)),
             PairPacket.Choice(H,K),PairPacket.Choice(I,J),
             PairPacket.family(U,vd,vp,vt,H,K,I,J,Raw.Code{Fn.Code{ps},Fn.Code{pt}},Raw.Code{Fn.Code{ds},Fn.Code{dt}},Fn.Code{pk},Fn.Code{dk}),
             Index.NextIndex{Index.NextIndex{emp}}),
           OutMembers.key(Index.At(2n),Vertex.Carrier(U,vd),Packet.Carriers(U,Index.At(2n),PairPacket.member(U,vp,vt)),
             PairPacket.Choice(H,K),PairPacket.Choice(I,J),
             PairPacket.family(U,vd,vp,vt,H,K,I,J,Raw.Code{Fn.Code{ps},Fn.Code{pt}},Raw.Code{Fn.Code{ds},Fn.Code{dt}},Fn.Code{pk},Fn.Code{dk}),
             Index.NextIndex{Index.NextIndex{emp}})} :
         Arrow.Code<U>},
        emp)

def key_g_binding_same(-n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +d: Index.At(n),
    +hk: {FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)) == Syntax.ReferenceSet{} : Syntax.DeclKind},
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool},
    +vd: Vertex.Code<U>, +vp: Vertex.Code<U>, +vt: Vertex.Code<U>,
    +p_arr: Arrow.Code<U>, +d_arr: Arrow.Code<U>,
    +ep: Packet.Edge<U,vd,vp>, +ed: Packet.Edge<U,vd,vt>,
    +hep: {Packet.edge(U,vd,vp,ep) == p_arr : Arrow.Code<U>},
    +hed: {Packet.edge(U,vd,vt,ed) == d_arr : Arrow.Code<U>},
    +gvd: GraphVertexAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,g,d,vd),
    +gvp: GraphVertexAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,g,Interpret.parent_or_self(n,m,d),vp),
    +gvt: GraphVertexAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,g,Interpret.target_or_self(n,m,d),vt),
    +gep: GraphEdgeAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
      g,FamOcc.Ordinary{d,Family.MapBox{Slots.ParentMap{LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp)}}},p_arr),
    +ged: GraphEdgeAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
      g,FamOcc.Ordinary{d,Family.MapBox{Slots.DereferenceMap{LocalId.set_reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)),hk)}}},d_arr)) ->
    Graph.Same(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<U>,Arrow.Code<U>,
      Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
        Vertex.Code<U>,Arrow.Code<U>,
        Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),
          Family.ClassBox<Index.At(n),Core.row_fn(n,m),d>,
          Family.MapBox<Index.At(n),Core.row_fn(n,m),d>,
          Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
          LocalBank.key_local(Index.At(n),Core.row_fn(n,m),d,hk,hp),
          LocalBank.role_binding(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),d)),
        g),
      Packet.fan_out_code(U,2n,pair_packet_from_edges(U,vd,vp,vt,ep,ed))):
  match g ep ed:
    case Graph.Code{Fn.Code{gv},Fn.Code{ge}} Packet.Edge{H,I,Raw.Code{Fn.Code{ps},Fn.Code{pt}},Fn.Code{pk}} Packet.Edge{K,J,Raw.Code{Fn.Code{ds},Fn.Code{dt}},Fn.Code{dk}}:
      (v => key_g_same_v_step(n,U,m,gv,d,hk,hp,vd,vp,vt,gvd,gvp,gvt,v),
       i => key_g_same_e_step(n,U,m,ge,d,hk,hp,vd,vp,vt,p_arr,d_arr,
         H,I,ps,pt,pk,K,J,ds,dt,dk,hep,hed,gep,ged,i))

def edge_boxed_head(-U: Data, -s: Vertex.Code<U>, -t: Vertex.Code<U>, e: Packet.Edge<U,s,t>) -> Data:
  match e:
    case Packet.Edge{H,I,q,k}: Vertex.Box<H>

def edge_boxed_id(-U: Data, -s: Vertex.Code<U>, -t: Vertex.Code<U>, e: Packet.Edge<U,s,t>) -> Data:
  match e:
    case Packet.Edge{H,I,q,k}: Vertex.Box<I>

def edge_boxed_span(-U: Data, +s: Vertex.Code<U>, +t: Vertex.Code<U>, e: Packet.Edge<U,s,t>) ->
    Raw.Code<Vertex.Carrier(U,s),Vertex.Carrier(U,t),edge_boxed_head(U,s,t,e)>:
  match e:
    case Packet.Edge{H,I,q,k}: Arrow.wrap_span(Vertex.Carrier(U,s),Vertex.Carrier(U,t),H,q)

def edge_boxed_key(-U: Data, -s: Vertex.Code<U>, -t: Vertex.Code<U>, e: Packet.Edge<U,s,t>) ->
    Fn.Code<edge_boxed_head(U,s,t,e),edge_boxed_id(U,s,t,e)>:
  match e:
    case Packet.Edge{H,I,q,k}: Arrow.wrap_key(H,I,k)

def BranchMemberIso(-U: Data, +vd: Vertex.Code<U>, +vp: Vertex.Code<U>, +vt: Vertex.Code<U>,
    +ep: Packet.Edge<U,vd,vp>, +ed: Packet.Edge<U,vd,vt>,
    +rc: Vertex.Code<Pair.LinkPair<U,U>>, +rd: Vertex.Code<Pair.LinkPair<U,U>>,
    i: Index.At(2n)) -> Type:
  match i:
    case Index.ZeroIndex{}:
      Iso.Iso<Vertex.Carrier(U,vd),Vertex.Carrier(U,vp),
        edge_boxed_head(U,vd,vp,ep),
        Vertex.Box<Interpret.RestrictedLink<U,vp,vd,rc>>,
        edge_boxed_id(U,vd,vp,ep),
        Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>>,
        edge_boxed_span(U,vd,vp,ep),
        Arrow.wrap_span(Vertex.Carrier(U,vd),Vertex.Carrier(U,vp),
          Interpret.RestrictedLink<U,vp,vd,rc>,
          Raw.inverse(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
            Interpret.RestrictedLink<U,vp,vd,rc>,Interpret.rel_span(U,vp,vd,rc))),
        edge_boxed_key(U,vd,vp,ep),
        Arrow.wrap_key(Interpret.RestrictedLink<U,vp,vd,rc>,
          Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,
          Interpret.rel_key(U,vp,vd,rc))>
    case Index.NextIndex{j}:
      Iso.Iso<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
        edge_boxed_head(U,vd,vt,ed),
        Vertex.Box<Interpret.RestrictedLink<U,vd,vt,rd>>,
        edge_boxed_id(U,vd,vt,ed),
        Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>>,
        edge_boxed_span(U,vd,vt,ed),
        Arrow.wrap_span(Vertex.Carrier(U,vd),Vertex.Carrier(U,vt),
          Interpret.RestrictedLink<U,vd,vt,rd>,Interpret.rel_span(U,vd,vt,rd)),
        edge_boxed_key(U,vd,vt,ed),
        Arrow.wrap_key(Interpret.RestrictedLink<U,vd,vt,rd>,
          Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>,
          Interpret.rel_key(U,vd,vt,rd))>

def transport_pair_isos_at(-U: Data, +vd: Vertex.Code<U>, +vp: Vertex.Code<U>, +vt: Vertex.Code<U>,
    -H: Data, -I: Data,
    -ps: H -> Vertex.Carrier(U,vd), -pt: H -> Vertex.Carrier(U,vp), -pk: H -> I,
    -K: Data, -J: Data,
    -ds: K -> Vertex.Carrier(U,vd), -dt: K -> Vertex.Carrier(U,vt), -dk: K -> J,
    +rc: Vertex.Code<Pair.LinkPair<U,U>>, +rd: Vertex.Code<Pair.LinkPair<U,U>>,
    +i: Index.At(2n),
    pair:
      BranchMemberIso(U,vd,vp,vt,
        Packet.Edge{H,I,Raw.Code{Fn.Code{ps},Fn.Code{pt}},Fn.Code{pk}},
        Packet.Edge{K,J,Raw.Code{Fn.Code{ds},Fn.Code{dt}},Fn.Code{dk}},
        rc,rd,i) &
      BranchMemberIso(U,vd,vp,vt,
        Packet.Edge{H,I,Raw.Code{Fn.Code{ps},Fn.Code{pt}},Fn.Code{pk}},
        Packet.Edge{K,J,Raw.Code{Fn.Code{ds},Fn.Code{dt}},Fn.Code{dk}},
        rc,rd,i)) ->
    (BagKeyTransport.MemberIso(
       Index.At(2n),Vertex.Carrier(U,vd),
       Packet.Carriers(U,Index.At(2n),PairPacket.member(U,vp,vt)),
       Packet.Boxes(Index.At(2n),PairPacket.Choice(H,K)),
       Packet.Boxes(Index.At(2n),PairPacket.Choice(
         Interpret.RestrictedLink<U,vp,vd,rc>,Interpret.RestrictedLink<U,vd,vt,rd>)),
       Packet.Boxes(Index.At(2n),PairPacket.Choice(I,J)),
       Packet.Boxes(Index.At(2n),PairPacket.Choice(
         Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,
         Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>)),
       Packet.wrap_out(Index.At(2n),Vertex.Carrier(U,vd),
         Packet.Carriers(U,Index.At(2n),PairPacket.member(U,vp,vt)),
         PairPacket.Choice(H,K),PairPacket.Choice(I,J),
         PairPacket.family(U,vd,vp,vt,H,K,I,J,
           Raw.Code{Fn.Code{ps},Fn.Code{pt}},Raw.Code{Fn.Code{ds},Fn.Code{dt}},Fn.Code{pk},Fn.Code{dk})),
       Packet.wrap_out(Index.At(2n),Vertex.Carrier(U,vd),
         Packet.Carriers(U,Index.At(2n),PairPacket.member(U,vp,vt)),
         PairPacket.Choice(Interpret.RestrictedLink<U,vp,vd,rc>,Interpret.RestrictedLink<U,vd,vt,rd>),
         PairPacket.Choice(Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,
           Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>),
         PairPacket.family(U,vd,vp,vt,
           Interpret.RestrictedLink<U,vp,vd,rc>,Interpret.RestrictedLink<U,vd,vt,rd>,
           Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,
           Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>,
           Raw.inverse(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
             Interpret.RestrictedLink<U,vp,vd,rc>,Interpret.rel_span(U,vp,vd,rc)),
           Interpret.rel_span(U,vd,vt,rd),
           Interpret.rel_key(U,vp,vd,rc),Interpret.rel_key(U,vd,vt,rd))),
       i) &
     BagKeyTransport.MemberIso(
       Index.At(2n),Vertex.Carrier(U,vd),
       Packet.Carriers(U,Index.At(2n),PairPacket.member(U,vp,vt)),
       Packet.Boxes(Index.At(2n),PairPacket.Choice(H,K)),
       Packet.Boxes(Index.At(2n),PairPacket.Choice(
         Interpret.RestrictedLink<U,vp,vd,rc>,Interpret.RestrictedLink<U,vd,vt,rd>)),
       Packet.Boxes(Index.At(2n),PairPacket.Choice(I,J)),
       Packet.Boxes(Index.At(2n),PairPacket.Choice(
         Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,
         Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>)),
       Packet.wrap_out(Index.At(2n),Vertex.Carrier(U,vd),
         Packet.Carriers(U,Index.At(2n),PairPacket.member(U,vp,vt)),
         PairPacket.Choice(H,K),PairPacket.Choice(I,J),
         PairPacket.family(U,vd,vp,vt,H,K,I,J,
           Raw.Code{Fn.Code{ps},Fn.Code{pt}},Raw.Code{Fn.Code{ds},Fn.Code{dt}},Fn.Code{pk},Fn.Code{dk})),
       Packet.wrap_out(Index.At(2n),Vertex.Carrier(U,vd),
         Packet.Carriers(U,Index.At(2n),PairPacket.member(U,vp,vt)),
         PairPacket.Choice(Interpret.RestrictedLink<U,vp,vd,rc>,Interpret.RestrictedLink<U,vd,vt,rd>),
         PairPacket.Choice(Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,
           Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>),
         PairPacket.family(U,vd,vp,vt,
           Interpret.RestrictedLink<U,vp,vd,rc>,Interpret.RestrictedLink<U,vd,vt,rd>,
           Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,
           Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>,
           Raw.inverse(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
             Interpret.RestrictedLink<U,vp,vd,rc>,Interpret.rel_span(U,vp,vd,rc)),
           Interpret.rel_span(U,vd,vt,rd),
           Interpret.rel_key(U,vp,vd,rc),Interpret.rel_key(U,vd,vt,rd))),
       i)):
  match i:
    case Index.ZeroIndex{}: pair
    case Index.NextIndex{j}: pair

def transport_pair_key(-U: Data, +vd: Vertex.Code<U>, +vp: Vertex.Code<U>, +vt: Vertex.Code<U>,
    +ep: Packet.Edge<U,vd,vp>, +ed: Packet.Edge<U,vd,vt>,
    +rc: Vertex.Code<Pair.LinkPair<U,U>>, +rd: Vertex.Code<Pair.LinkPair<U,U>>,
    isos: @+i: Index.At(2n) ->
      (BranchMemberIso(U,vd,vp,vt,ep,ed,rc,rd,i) & BranchMemberIso(U,vd,vp,vt,ep,ed,rc,rd,i)),
    key_g: Dispatch.key(U,2n,pair_packet_from_edges(U,vd,vp,vt,ep,ed))) ->
    Dispatch.key(U,2n,
      PairPacket.packet(U,vd,vp,vt,
        Interpret.RestrictedLink<U,vp,vd,rc>,
        Interpret.RestrictedLink<U,vd,vt,rd>,
        Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,
        Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>,
        Raw.inverse(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
          Interpret.RestrictedLink<U,vp,vd,rc>,Interpret.rel_span(U,vp,vd,rc)),
        Interpret.rel_span(U,vd,vt,rd),
        Interpret.rel_key(U,vp,vd,rc),
        Interpret.rel_key(U,vd,vt,rd))):
  match ep ed:
    case Packet.Edge{H,I,Raw.Code{Fn.Code{ps},Fn.Code{pt}},Fn.Code{pk}} Packet.Edge{K,J,Raw.Code{Fn.Code{ds},Fn.Code{dt}},Fn.Code{dk}}:
      BagKeyTransport.key_forward(
        Index.At(2n),
        Vertex.Carrier(U,vd),
        Packet.Carriers(U,Index.At(2n),PairPacket.member(U,vp,vt)),
        Packet.Boxes(Index.At(2n),PairPacket.Choice(H,K)),
        Packet.Boxes(Index.At(2n),PairPacket.Choice(
          Interpret.RestrictedLink<U,vp,vd,rc>,
          Interpret.RestrictedLink<U,vd,vt,rd>)),
        Packet.Boxes(Index.At(2n),PairPacket.Choice(I,J)),
        Packet.Boxes(Index.At(2n),PairPacket.Choice(
          Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,
          Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>)),
        Packet.wrap_out(Index.At(2n),Vertex.Carrier(U,vd),
          Packet.Carriers(U,Index.At(2n),PairPacket.member(U,vp,vt)),
          PairPacket.Choice(H,K),PairPacket.Choice(I,J),
          PairPacket.family(U,vd,vp,vt,H,K,I,J,
            Raw.Code{Fn.Code{ps},Fn.Code{pt}},Raw.Code{Fn.Code{ds},Fn.Code{dt}},
            Fn.Code{pk},Fn.Code{dk})),
        Packet.wrap_out(Index.At(2n),Vertex.Carrier(U,vd),
          Packet.Carriers(U,Index.At(2n),PairPacket.member(U,vp,vt)),
          PairPacket.Choice(
            Interpret.RestrictedLink<U,vp,vd,rc>,
            Interpret.RestrictedLink<U,vd,vt,rd>),
          PairPacket.Choice(
            Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,
            Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>),
          PairPacket.family(U,vd,vp,vt,
            Interpret.RestrictedLink<U,vp,vd,rc>,
            Interpret.RestrictedLink<U,vd,vt,rd>,
            Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>,
            Pair.LinkPair<Vertex.Carrier(U,vd),Vertex.Carrier(U,vt)>,
            Raw.inverse(Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
              Interpret.RestrictedLink<U,vp,vd,rc>,Interpret.rel_span(U,vp,vd,rc)),
            Interpret.rel_span(U,vd,vt,rd),
            Interpret.rel_key(U,vp,vd,rc),
            Interpret.rel_key(U,vd,vt,rd))),
        i => transport_pair_isos_at(U,vd,vp,vt,H,I,ps,pt,pk,K,J,ds,dt,dk,rc,rd,i,isos(i)),
        key_g)

def edge_aligned_member_iso(-U: Data, +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>,
    +e: Packet.Edge<U,s_v,t_v>, +arr: Arrow.Code<U>,
    +he: {Packet.edge(U,s_v,t_v,e) == arr : Arrow.Code<U>},
    +src_eq: {Arrow.source(U,arr) == s_v : Vertex.Code<U>},
    +tgt_eq: {Arrow.target(U,arr) == t_v : Vertex.Code<U>},
    av1: Arrow.Valid(U,arr), av2: Arrow.Valid(U,arr), av3: Arrow.Valid(U,arr), av4: Arrow.Valid(U,arr),
    vs1: Vertex.Valid(U,s_v), vs2: Vertex.Valid(U,s_v), vs3: Vertex.Valid(U,s_v), vs4: Vertex.Valid(U,s_v),
    vt1: Vertex.Valid(U,t_v), vt2: Vertex.Valid(U,t_v), vt3: Vertex.Valid(U,t_v), vt4: Vertex.Valid(U,t_v),
    -H2: Data, -I2: Data,
    +q2: Raw.Code<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),H2>,
    +k2: Fn.Code<H2,I2>,
    iso: Iso.Iso<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
      Arrow.Head(U,arr),H2,Arrow.Identity(U,arr),I2,
      cast_span(U,arr,s_v,t_v,src_eq,tgt_eq),q2,Arrow.key(U,arr),k2>) ->
    Iso.Iso<Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
      edge_boxed_head(U,s_v,t_v,e),H2,
      edge_boxed_id(U,s_v,t_v,e),I2,
      edge_boxed_span(U,s_v,t_v,e),q2,
      edge_boxed_key(U,s_v,t_v,e),k2>:
  match e:
    case Packet.Edge{H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k}:
      +pe: Arrow.Code<U> = Arrow.Code{s_v,t_v,H,I,Raw.Code{Fn.Code{fs},Fn.Code{ft}},k}
      Iso.trans(Vertex.Carrier(U,s_v),Vertex.Carrier(U,t_v),
        Arrow.Head(U,pe),Arrow.Head(U,arr),H2,
        Arrow.Identity(U,pe),Arrow.Identity(U,arr),I2,
        cast_span(U,pe,s_v,t_v,{==},{==}),
        cast_span(U,arr,s_v,t_v,src_eq,tgt_eq),
        q2,
        Arrow.key(U,pe),Arrow.key(U,arr),k2,
        aligned_arrow_iso(U,pe,arr,he,s_v,t_v,{==},{==},src_eq,tgt_eq,
          av1,av2,av3,av4,vs1,vs2,vs3,vs4,vt1,vt2,vt3,vt4),
        iso)

def KeyParentMemberIsoType(+n: Nat, -U: Data, +m: Core.Core<n>,
    +tab: ModelTable<n,U>, +root: U, +d: Index.At(n),
    +ep: Packet.Edge<U,
      Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
      Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d))>) -> Type:
  Iso.Iso<
    Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d)),
    Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d))),
    edge_boxed_head(U,
      Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
      Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d)),ep),
    Arrow.Head(U,Interpret.parent_arrow(n,U,m,normalize_code(n,U,tab,root),d)),
    edge_boxed_id(U,
      Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
      Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d)),ep),
    Arrow.Identity(U,Interpret.parent_arrow(n,U,m,normalize_code(n,U,tab,root),d)),
    edge_boxed_span(U,
      Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
      Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d)),ep),
    Arrow.span(U,Interpret.parent_arrow(n,U,m,normalize_code(n,U,tab,root),d)),
    edge_boxed_key(U,
      Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
      Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d)),ep),
    Arrow.key(U,Interpret.parent_arrow(n,U,m,normalize_code(n,U,tab,root),d))>

def key_parent_member_iso_go(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    +d: Index.At(n),
    +hpres: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool},
    +ep: Packet.Edge<U,
      Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
      Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d))>,
    +hep: {Packet.edge(U,
      Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
      Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d)),ep) ==
      tab_parent_arrow(n,U,tab,d) : Arrow.Code<U>},
    a16: Structural.Copies(16n,NormAdm(n,U,m,g)),
    a42: Structural.Copies(42n,NormAdm(n,U,m,g)),
    model: Bridge.LocalIsModel(n,U,m,g),
    iw: LocalInverseWitnesses(n,U,m,g)) ->
    KeyParentMemberIsoType(n,U,m,tab,root,d,ep):
  match a16:
    case (ap1,(ap2,(ap3,(ap4,(vd1,(vd2,(vd3,(vd4,(vp1,(vp2,(vp3,(vp4,ar)))))))))))):
      +s: Structural.Configuration<n,U> = normalize_code(n,U,tab,root)
      +pos: Index.At(n) = Interpret.parent_or_self(n,m,d)
      +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
      +vp: Vertex.Code<U> = Structural.head_at(n,U,s,pos)
      +p_arr: Arrow.Code<U> = tab_parent_arrow(n,U,tab,d)
      edge_aligned_member_iso(U,vd,vp,ep,p_arr,hep,
        parent_src_aligned(n,U,m,g,tab,root,aligned,d,hpres),
        parent_tgt_aligned(n,U,m,g,tab,root,aligned,d,hpres),
        tab_parent_arrow_valid(n,U,m,g,tab,aligned,d,hpres,ap1),
        tab_parent_arrow_valid(n,U,m,g,tab,aligned,d,hpres,ap2),
        tab_parent_arrow_valid(n,U,m,g,tab,aligned,d,hpres,ap3),
        tab_parent_arrow_valid(n,U,m,g,tab,aligned,d,hpres,ap4),
        normalize_admitted(n,U,m,g,tab,root,aligned,vd1)(d),
        normalize_admitted(n,U,m,g,tab,root,aligned,vd2)(d),
        normalize_admitted(n,U,m,g,tab,root,aligned,vd3)(d),
        normalize_admitted(n,U,m,g,tab,root,aligned,vd4)(d),
        normalize_admitted(n,U,m,g,tab,root,aligned,vp1)(pos),
        normalize_admitted(n,U,m,g,tab,root,aligned,vp2)(pos),
        normalize_admitted(n,U,m,g,tab,root,aligned,vp3)(pos),
        normalize_admitted(n,U,m,g,tab,root,aligned,vp4)(pos),
        Arrow.Head(U,Interpret.parent_arrow(n,U,m,s,d)),
        Arrow.Identity(U,Interpret.parent_arrow(n,U,m,s,d)),
        Arrow.span(U,Interpret.parent_arrow(n,U,m,s,d)),
        Arrow.key(U,Interpret.parent_arrow(n,U,m,s,d)),
        parent_iso(n,U,m,g,tab,root,aligned,a42,model,iw,d,hpres))

def key_parent_member_iso_one(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    +d: Index.At(n),
    +hpres: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool},
    +ep: Packet.Edge<U,
      Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
      Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d))>,
    +hep: {Packet.edge(U,
      Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
      Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d)),ep) ==
      tab_parent_arrow(n,U,tab,d) : Arrow.Code<U>},
    adms: Structural.Copies(58n,NormAdm(n,U,m,g)),
    model: Bridge.LocalIsModel(n,U,m,g),
    iw: LocalInverseWitnesses(n,U,m,g)) ->
    KeyParentMemberIsoType(n,U,m,tab,root,d,ep):
  with_split_copies(16n,42n,NormAdm(n,U,m,g),KeyParentMemberIsoType(n,U,m,tab,root,d,ep),adms,
    a16 => a42 => key_parent_member_iso_go(n,U,m,g,tab,root,aligned,d,hpres,ep,hep,a16,a42,model,iw))

def KeyDerefMemberIsoType(+n: Nat, -U: Data, +m: Core.Core<n>,
    +tab: ModelTable<n,U>, +root: U, +d: Index.At(n),
    +ed: Packet.Edge<U,
      Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
      Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d))>) -> Type:
  Iso.Iso<
    Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),d)),
    Vertex.Carrier(U,Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d))),
    edge_boxed_head(U,
      Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
      Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d)),ed),
    Arrow.Head(U,Interpret.deref_arrow(n,U,m,normalize_code(n,U,tab,root),d)),
    edge_boxed_id(U,
      Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
      Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d)),ed),
    Arrow.Identity(U,Interpret.deref_arrow(n,U,m,normalize_code(n,U,tab,root),d)),
    edge_boxed_span(U,
      Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
      Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d)),ed),
    Arrow.span(U,Interpret.deref_arrow(n,U,m,normalize_code(n,U,tab,root),d)),
    edge_boxed_key(U,
      Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
      Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d)),ed),
    Arrow.key(U,Interpret.deref_arrow(n,U,m,normalize_code(n,U,tab,root),d))>

def key_deref_member_iso_go(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    +d: Index.At(n),
    +ed: Packet.Edge<U,
      Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
      Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d))>,
    +hed: {Packet.edge(U,
      Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
      Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d)),ed) ==
      tab_deref_arrow(n,U,tab,d) : Arrow.Code<U>},
    a16: Structural.Copies(16n,NormAdm(n,U,m,g)),
    a14: Structural.Copies(14n,NormAdm(n,U,m,g)),
    model: Bridge.LocalIsModel(n,U,m,g)) ->
    KeyDerefMemberIsoType(n,U,m,tab,root,d,ed):
  match a16:
    case (ad1,(ad2,(ad3,(ad4,(ad5,(ad6,(ad7,(ad8,(vd1,(vd2,(vd3,(vd4,(vt1,(vt2,(vt3,(vt4,ar)))))))))))))))):
      +s: Structural.Configuration<n,U> = normalize_code(n,U,tab,root)
      +tos: Index.At(n) = Interpret.target_or_self(n,m,d)
      +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
      +vt: Vertex.Code<U> = Structural.head_at(n,U,s,tos)
      +d_arr: Arrow.Code<U> = tab_deref_arrow(n,U,tab,d)
      edge_aligned_member_iso(U,vd,vt,ed,d_arr,hed,
        deref_src_aligned(n,U,m,g,tab,root,aligned,d),
        deref_tgt_aligned(n,U,m,g,tab,root,aligned,d),
        tab_deref_arrow_valid(n,U,m,g,tab,aligned,d,ad1,ad2),
        tab_deref_arrow_valid(n,U,m,g,tab,aligned,d,ad3,ad4),
        tab_deref_arrow_valid(n,U,m,g,tab,aligned,d,ad5,ad6),
        tab_deref_arrow_valid(n,U,m,g,tab,aligned,d,ad7,ad8),
        normalize_admitted(n,U,m,g,tab,root,aligned,vd1)(d),
        normalize_admitted(n,U,m,g,tab,root,aligned,vd2)(d),
        normalize_admitted(n,U,m,g,tab,root,aligned,vd3)(d),
        normalize_admitted(n,U,m,g,tab,root,aligned,vd4)(d),
        normalize_admitted(n,U,m,g,tab,root,aligned,vt1)(tos),
        normalize_admitted(n,U,m,g,tab,root,aligned,vt2)(tos),
        normalize_admitted(n,U,m,g,tab,root,aligned,vt3)(tos),
        normalize_admitted(n,U,m,g,tab,root,aligned,vt4)(tos),
        Arrow.Head(U,Interpret.deref_arrow(n,U,m,s,d)),
        Arrow.Identity(U,Interpret.deref_arrow(n,U,m,s,d)),
        Arrow.span(U,Interpret.deref_arrow(n,U,m,s,d)),
        Arrow.key(U,Interpret.deref_arrow(n,U,m,s,d)),
        deref_iso(n,U,m,g,tab,root,aligned,a14,model,d))

def key_deref_member_iso_one(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    +d: Index.At(n),
    +ed: Packet.Edge<U,
      Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
      Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d))>,
    +hed: {Packet.edge(U,
      Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
      Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d)),ed) ==
      tab_deref_arrow(n,U,tab,d) : Arrow.Code<U>},
    adms: Structural.Copies(58n,NormAdm(n,U,m,g)),
    model: Bridge.LocalIsModel(n,U,m,g)) ->
    KeyDerefMemberIsoType(n,U,m,tab,root,d,ed):
  with_split_copies(16n,42n,NormAdm(n,U,m,g),KeyDerefMemberIsoType(n,U,m,tab,root,d,ed),adms,a16 => a42 =>
    with_split_copies(14n,28n,NormAdm(n,U,m,g),KeyDerefMemberIsoType(n,U,m,tab,root,d,ed),a42,a14 => a28_unused =>
      key_deref_member_iso_go(n,U,m,g,tab,root,aligned,d,ed,hed,a16,a14,model)))

def key_branch_member_isos(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    +d: Index.At(n),
    +hpres: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool},
    +ep: Packet.Edge<U,
      Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
      Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d))>,
    +ed: Packet.Edge<U,
      Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
      Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d))>,
    +hep: {Packet.edge(U,
      Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
      Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d)),ep) ==
      tab_parent_arrow(n,U,tab,d) : Arrow.Code<U>},
    +hed: {Packet.edge(U,
      Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
      Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d)),ed) ==
      tab_deref_arrow(n,U,tab,d) : Arrow.Code<U>},
    adms1: Structural.Copies(58n,NormAdm(n,U,m,g)),
    adms2: Structural.Copies(58n,NormAdm(n,U,m,g)),
    model1: Bridge.LocalIsModel(n,U,m,g),
    model2: Bridge.LocalIsModel(n,U,m,g),
    iw1: LocalInverseWitnesses(n,U,m,g),
    iw2: LocalInverseWitnesses(n,U,m,g),
    +i: Index.At(2n)) ->
    (BranchMemberIso(U,
       Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
       Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d)),
       Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d)),
       ep,ed,
       Structural.contains_at(n,U,normalize_code(n,U,tab,root),d),
       Structural.deref_at(n,U,normalize_code(n,U,tab,root),d),i) &
     BranchMemberIso(U,
       Structural.head_at(n,U,normalize_code(n,U,tab,root),d),
       Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.parent_or_self(n,m,d)),
       Structural.head_at(n,U,normalize_code(n,U,tab,root),Interpret.target_or_self(n,m,d)),
       ep,ed,
       Structural.contains_at(n,U,normalize_code(n,U,tab,root),d),
       Structural.deref_at(n,U,normalize_code(n,U,tab,root),d),i)):
  match i:
    case Index.ZeroIndex{}:
      (key_parent_member_iso_one(n,U,m,g,tab,root,aligned,d,hpres,ep,hep,adms1,model1,iw1),
       key_parent_member_iso_one(n,U,m,g,tab,root,aligned,d,hpres,ep,hep,adms2,model2,iw2))
    case Index.NextIndex{j}:
      (key_deref_member_iso_one(n,U,m,g,tab,root,aligned,d,ed,hed,adms1,model1),
       key_deref_member_iso_one(n,U,m,g,tab,root,aligned,d,ed,hed,adms2,model2))

def g_holds_literal_key(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    model: Bridge.LocalIsModel(n,U,m,g),
    +d: Index.At(n),
    +hk: {FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)) == Syntax.ReferenceSet{} : Syntax.DeclKind},
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool}) ->
    FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
      Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),
      g,Bridge.local_formula(n,m,LocalId.LiteralKey{d,hk,hp})):
  Bridge.local_holds_at(n,U,m,g,model,LocalId.LiteralKey{d,hk,hp})

def g_reflect_literal_key(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +d: Index.At(n),
    +hk: {FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)) == Syntax.ReferenceSet{} : Syntax.DeclKind},
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool},
    +q_g: Packet.FanOut<U,2n>,
    same: Graph.Same(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<U>,Arrow.Code<U>,
      Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
        Vertex.Code<U>,Arrow.Code<U>,
        Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),
          Family.ClassBox<Index.At(n),Core.row_fn(n,m),d>,
          Family.MapBox<Index.At(n),Core.row_fn(n,m),d>,
          Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
          LocalBank.key_local(Index.At(n),Core.row_fn(n,m),d,hk,hp),
          LocalBank.role_binding(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),d)),
        g),
      Packet.fan_out_code(U,2n,q_g)),
    holds: FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
      Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),
      g,Bridge.local_formula(n,m,LocalId.LiteralKey{d,hk,hp}))) ->
    Dispatch.key(U,2n,q_g):
  KeyReflection.reflect(U,2n,q_g,
    Concrete.respects(U)(Builtin.KeyFamily{2n},
      Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
        Vertex.Code<U>,Arrow.Code<U>,
        Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),
          Family.ClassBox<Index.At(n),Core.row_fn(n,m),d>,
          Family.MapBox<Index.At(n),Core.row_fn(n,m),d>,
          Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
          LocalBank.key_local(Index.At(n),Core.row_fn(n,m),d,hk,hp),
          LocalBank.role_binding(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),d)),
        g),
      Packet.fan_out_code(U,2n,q_g),
      same,
      holds))

def normalize_keys_go(+n: Nat, -U: Data, +m: Core.Core<n>,
    +wf: Core.WellFormed<n,m>, +sup: Core.Supported<n,m>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    ps6: Structural.Copies(6n,Structural.Parents(n,U,m,normalize_code(n,U,tab,root))),
    rs6: Structural.Copies(6n,Structural.References(n,U,m,normalize_code(n,U,tab,root))),
    adms6_s: Structural.Copies(6n,NormAdm(n,U,m,g)),
    adms_tr1: Structural.Copies(58n,NormAdm(n,U,m,g)),
    adms_tr2: Structural.Copies(58n,NormAdm(n,U,m,g)),
    m3_k: Structural.Copies(3n,Bridge.LocalIsModel(n,U,m,g)),
    iw2_tr: Structural.Copies(2n,LocalInverseWitnesses(n,U,m,g))) ->
    Structural.Keys(n,U,m,normalize_code(n,U,tab,root)):
  match m3_k:
    case (m_tr1,(m_tr2,(m_key,mr))):
      match iw2_tr:
        case (iw1,(iw2,iwr)):
          d => hk_in => xu => yu => ant =>
            +hk: {FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)) == Syntax.ReferenceSet{} : Syntax.DeclKind} = hk_in
            +href: {ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))) == True{} : Bool} =
              Bridge.set_kind_is_reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)),hk)
            +hpres: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool} =
              Bridge.reference_has_parent(n,m,wf,sup,d,href)
            +s: Structural.Configuration<n,U> = normalize_code(n,U,tab,root)
            +pos: Index.At(n) = Interpret.parent_or_self(n,m,d)
            +tos: Index.At(n) = Interpret.target_or_self(n,m,d)
            +hp_some: {Core.row_parent(n,m,d) == Some{pos} : Maybe<&2,Index.At(n)>} =
              Bridge.parent_present(n,m,d,hpres)
            +ht_some: {Core.row_target(n,m,d) == Some{tos} : Maybe<&2,Index.At(n)>} =
              Bridge.target_present(n,m,d,href)
            +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
            +vp: Vertex.Code<U> = Structural.head_at(n,U,s,pos)
            +vt: Vertex.Code<U> = Structural.head_at(n,U,s,tos)
            +p_arr: Arrow.Code<U> = tab_parent_arrow(n,U,tab,d)
            +d_arr: Arrow.Code<U> = tab_deref_arrow(n,U,tab,d)
            +psrc: {Arrow.source(U,p_arr) == vd : Vertex.Code<U>} = parent_src_aligned(n,U,m,g,tab,root,aligned,d,hpres)
            +ptgt: {Arrow.target(U,p_arr) == vp : Vertex.Code<U>} = parent_tgt_aligned(n,U,m,g,tab,root,aligned,d,hpres)
            +dsrc: {Arrow.source(U,d_arr) == vd : Vertex.Code<U>} = deref_src_aligned(n,U,m,g,tab,root,aligned,d)
            +dtgt: {Arrow.target(U,d_arr) == vt : Vertex.Code<U>} = deref_tgt_aligned(n,U,m,g,tab,root,aligned,d)
            +ep: Packet.Edge<U,vd,vp> = arrow_to_packet_edge(U,p_arr,vd,vp,psrc,ptgt)
            +ed: Packet.Edge<U,vd,vt> = arrow_to_packet_edge(U,d_arr,vd,vt,dsrc,dtgt)
            +hep: {Packet.edge(U,vd,vp,ep) == p_arr : Arrow.Code<U>} = arrow_to_packet_edge_eq(U,p_arr,vd,vp,psrc,ptgt)
            +hed: {Packet.edge(U,vd,vt,ed) == d_arr : Arrow.Code<U>} = arrow_to_packet_edge_eq(U,d_arr,vd,vt,dsrc,dtgt)
            +evd: {tab_head(n,U,tab,d) == vd : Vertex.Code<U>} =
              Equal.sym(Vertex.Code<U>,vd,tab_head(n,U,tab,d),normalize_head_eq(n,U,tab,root,d))
            +evp: {tab_head(n,U,tab,pos) == vp : Vertex.Code<U>} =
              Equal.sym(Vertex.Code<U>,vp,tab_head(n,U,tab,pos),normalize_head_eq(n,U,tab,root,pos))
            +evt: {tab_head(n,U,tab,tos) == vt : Vertex.Code<U>} =
              Equal.sym(Vertex.Code<U>,vt,tab_head(n,U,tab,tos),normalize_head_eq(n,U,tab,root,tos))
            +hsa: HeadSlotAligned<n,U,m,g,tab,d> = slot_head(n,U,m,g,tab,d,table_aligned_at(n,U,m,g,tab,aligned,d))
            +dsa: DerefSlotAligned<n,U,m,g,tab,d> = slot_deref(n,U,m,g,tab,d,table_aligned_at(n,U,m,g,tab,aligned,d))
            +q_g: Packet.FanOut<U,2n> = pair_packet_from_edges(U,vd,vp,vt,ep,ed)
            key_g: Dispatch.key(U,2n,q_g) =
              g_reflect_literal_key(n,U,m,g,d,hk,hpres,q_g,
                key_g_binding_same(n,U,m,g,d,hk,hpres,vd,vp,vt,p_arr,d_arr,ep,ed,hep,hed,
                  gva_with_eq(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
                    g,d,tab_head(n,U,tab,d),vd,slot_vertex_at(n,U,m,g,tab,d,table_aligned_at(n,U,m,g,tab,aligned,d)),evd),
                  gva_with_eq(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
                    g,pos,tab_head(n,U,tab,pos),vp,slot_vertex_at(n,U,m,g,tab,pos,table_aligned_at(n,U,m,g,tab,aligned,pos)),evp),
                  gva_with_eq(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
                    g,tos,tab_head(n,U,tab,tos),vt,slot_vertex_at(n,U,m,g,tab,tos,table_aligned_at(n,U,m,g,tab,aligned,tos)),evt),
                  active_parent_edge(n,U,m,g,tab,d,hsa,hpres),
                  active_deref_edge_en(n,U,m,g,tab,d,dsa,LocalId.set_reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)),hk))),
                g_holds_literal_key(n,U,m,g,m_key,d,hk,hpres))
            Interpret.key_local_to_keys(n,U,m,s,
              normalize_typed(n,U,m,g,tab,root,aligned),
              ps6,rs6,
              normalize_admitted_copies(6n,n,U,m,g,tab,root,aligned,adms6_s),
              d,pos,tos,hp_some,ht_some,
              transport_pair_key(U,vd,vp,vt,ep,ed,
                Structural.contains_at(n,U,s,d),
                Structural.deref_at(n,U,s,d),
                i => key_branch_member_isos(n,U,m,g,tab,root,aligned,d,hpres,ep,ed,hep,hed,
                  adms_tr1,adms_tr2,m_tr1,m_tr2,iw1,iw2,i),
                key_g),
              xu,yu,ant)

def normalize_keys(+n: Nat, -U: Data, +m: Core.Core<n>,
    +wf: Core.WellFormed<n,m>, +sup: Core.Supported<n,m>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    adms: Structural.Copies(812n,NormAdm(n,U,m,g)),
    models: Structural.Copies(51n,Bridge.LocalIsModel(n,U,m,g)),
    iws: Structural.Copies(14n,LocalInverseWitnesses(n,U,m,g))) ->
    Structural.Keys(n,U,m,normalize_code(n,U,tab,root)):
  with_split_copies(510n,302n,NormAdm(n,U,m,g),Structural.Keys(n,U,m,normalize_code(n,U,tab,root)),adms,a510_p => a302_rest =>
    with_split_copies(180n,122n,NormAdm(n,U,m,g),Structural.Keys(n,U,m,normalize_code(n,U,tab,root)),a302_rest,a180_r => a122_k =>
      with_split_copies(6n,116n,NormAdm(n,U,m,g),Structural.Keys(n,U,m,normalize_code(n,U,tab,root)),a122_k,a6_s => a116_tr =>
        with_split_copies(58n,58n,NormAdm(n,U,m,g),Structural.Keys(n,U,m,normalize_code(n,U,tab,root)),a116_tr,a58_1 => a58_2 =>
          with_split_copies(24n,27n,Bridge.LocalIsModel(n,U,m,g),Structural.Keys(n,U,m,normalize_code(n,U,tab,root)),models,m24_p => m27_rest =>
            with_split_copies(24n,3n,Bridge.LocalIsModel(n,U,m,g),Structural.Keys(n,U,m,normalize_code(n,U,tab,root)),m27_rest,m24_r => m3_k =>
              with_split_copies(6n,8n,LocalInverseWitnesses(n,U,m,g),Structural.Keys(n,U,m,normalize_code(n,U,tab,root)),iws,iw6_1 => iw8_rest =>
                with_split_copies(6n,2n,LocalInverseWitnesses(n,U,m,g),Structural.Keys(n,U,m,normalize_code(n,U,tab,root)),iw8_rest,iw6_2 => iw2_tr =>
                  normalize_keys_go(n,U,m,wf,sup,g,tab,root,aligned,
                    normalize_parents_copies(6n,n,U,m,g,tab,root,aligned,a510_p,m24_p,iw6_1,iw6_2),
                    normalize_references_copies(6n,n,U,m,g,tab,root,aligned,a180_r,m24_r),
                    a6_s,a58_1,a58_2,m3_k,iw2_tr)))))))))

def normalize_multiplicities_go(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    a6_1: Structural.Copies(6n,NormAdm(n,U,m,g)),
    a6_2: Structural.Copies(6n,NormAdm(n,U,m,g)),
    a2_s: Structural.Copies(2n,NormAdm(n,U,m,g)),
    bti1: BatchTableInputs(n,U,tab),
    bti2: BatchTableInputs(n,U,tab),
    models: Structural.Copies(3n,Bridge.LocalIsModel(n,U,m,g))) ->
    Structural.Multiplicities(n,U,m,normalize_code(n,U,tab,root)):
  match a2_s:
    case (as1,(as2,asr)):
      match models:
        case (mh1,(mh2,(mm,mr))):
          d => p => hp_in => pu => hp_mem =>
            +hp: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>} = hp_in
            +hpres: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool} =
              Bridge.parent_some_present(n,Core.row_parent(n,m,d),p,hp)
            +s: Structural.Configuration<n,U> = normalize_code(n,U,tab,root)
            +pos: Index.At(n) = Interpret.parent_or_self(n,m,d)
            +vp: Vertex.Code<U> = Structural.head_at(n,U,s,pos)
            +vd: Vertex.Code<U> = Structural.head_at(n,U,s,d)
            +h_arr: Arrow.Code<U> = tab_head_arrow(n,U,tab,d)
            +hsrc: {Arrow.source(U,h_arr) == vp : Vertex.Code<U>} = head_src_aligned(n,U,m,g,tab,root,aligned,d)
            +htgt: {Arrow.target(U,h_arr) == vd : Vertex.Code<U>} = head_tgt_aligned(n,U,m,g,tab,root,aligned,d)
            +map: Family.MapBox<Index.At(n),Core.row_fn(n,m),d> =
              Family.MapBox{Slots.HeadMap{LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hpres)}}
            +he_at: GraphEdgeAt(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>,
                g,FamOcc.Ordinary{d,map},h_arr) =
              active_head_edge(n,U,m,g,tab,d,slot_head(n,U,m,g,tab,d,table_aligned_at(n,U,m,g,tab,aligned,d)),hpres)
            Interpret.head_multiplicity_to(n,U,m,s,
              normalize_batch_contains_heads(n,U,m,g,tab,root,aligned),
              normalize_admitted(n,U,m,g,tab,root,aligned,as1),
              normalize_admitted(n,U,m,g,tab,root,aligned,as2),
              d,p,hp,
              MultTransport.target_forward(
                Vertex.Carrier(U,vp),Vertex.Carrier(U,vd),
                Arrow.Head(U,h_arr),
                Vertex.Box<Interpret.RestrictedLink<U,vp,vd,Structural.contains_at(n,U,s,d)>>,
                Arrow.Identity(U,h_arr),
                Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vd)>>,
                cast_span(U,h_arr,vp,vd,hsrc,htgt),
                Arrow.span(U,Interpret.head_arrow(n,U,m,s,d)),
                Arrow.key(U,h_arr),
                Arrow.key(U,Interpret.head_arrow(n,U,m,s,d)),
                Core.row_mult(n,m,d),
                head_iso(n,U,m,g,tab,root,aligned,a6_1,bti1,mh1,d),
                head_iso(n,U,m,g,tab,root,aligned,a6_2,bti2,mh2,d),
                cast_span_mult(U,h_arr,vp,vd,hsrc,htgt,Core.row_mult(n,m,d),
                  g_reflect_mult(n,U,m,g,d,map,h_arr,he_at,
                    g_holds_mult(n,U,m,g,mm,d,map)))),
              pu,hp_mem)

def normalize_multiplicities(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    adms: Structural.Copies(14n,NormAdm(n,U,m,g)),
    bti1: BatchTableInputs(n,U,tab),
    bti2: BatchTableInputs(n,U,tab),
    models: Structural.Copies(3n,Bridge.LocalIsModel(n,U,m,g))) ->
    Structural.Multiplicities(n,U,m,normalize_code(n,U,tab,root)):
  with_split_copies(6n,8n,NormAdm(n,U,m,g),Structural.Multiplicities(n,U,m,normalize_code(n,U,tab,root)),adms,a6_1 => a8_rest =>
    with_split_copies(6n,2n,NormAdm(n,U,m,g),Structural.Multiplicities(n,U,m,normalize_code(n,U,tab,root)),a8_rest,a6_2 => a2_s =>
      normalize_multiplicities_go(n,U,m,g,tab,root,aligned,a6_1,a6_2,a2_s,bti1,bti2,models)))

def local_conditions_go(+n: Nat, -U: Data, +m: Core.Core<n>,
    +wf: Core.WellFormed<n,m>, +sup: Core.Supported<n,m>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    a85_p: Structural.Copies(85n,NormAdm(n,U,m,g)),
    a30_r: Structural.Copies(30n,NormAdm(n,U,m,g)),
    a812_k: Structural.Copies(812n,NormAdm(n,U,m,g)),
    a14_m: Structural.Copies(14n,NormAdm(n,U,m,g)),
    bti1: BatchTableInputs(n,U,tab),
    bti2: BatchTableInputs(n,U,tab),
    m_inh: Bridge.LocalIsModel(n,U,m,g),
    m4_p: Structural.Copies(4n,Bridge.LocalIsModel(n,U,m,g)),
    m4_r: Structural.Copies(4n,Bridge.LocalIsModel(n,U,m,g)),
    m51_k: Structural.Copies(51n,Bridge.LocalIsModel(n,U,m,g)),
    m3_m: Structural.Copies(3n,Bridge.LocalIsModel(n,U,m,g)),
    iws: Structural.Copies(16n,LocalInverseWitnesses(n,U,m,g))) ->
    Bridge.LocalConditions(n,U,m,normalize_code(n,U,tab,root)):
  match iws:
    case (iw_p1,(iw_p2,iw14_k)):
      (normalize_inherits(n,U,m,g,tab,root,aligned,m_inh),
       (normalize_parents(n,U,m,g,tab,root,aligned,a85_p,m4_p,iw_p1,iw_p2),
        (normalize_references(n,U,m,g,tab,root,aligned,a30_r,m4_r),
         (normalize_keys(n,U,m,wf,sup,g,tab,root,aligned,a812_k,m51_k,iw14_k),
          normalize_multiplicities(n,U,m,g,tab,root,aligned,a14_m,bti1,bti2,m3_m)))))

# [proof->req~clafer-structural-satisfaction~1]
def local_conditions(+n: Nat, -U: Data, +m: Core.Core<n>,
    +wf: Core.WellFormed<n,m>, +sup: Core.Supported<n,m>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    adms: Structural.Copies(941n,NormAdm(n,U,m,g)),
    bti1: BatchTableInputs(n,U,tab),
    bti2: BatchTableInputs(n,U,tab),
    models: Structural.Copies(63n,Bridge.LocalIsModel(n,U,m,g)),
    iws: Structural.Copies(16n,LocalInverseWitnesses(n,U,m,g))) ->
    Bridge.LocalConditions(n,U,m,normalize_code(n,U,tab,root)):
  match models:
    case (m_inh,m62_rest):
      with_split_copies(85n,856n,NormAdm(n,U,m,g),Bridge.LocalConditions(n,U,m,normalize_code(n,U,tab,root)),adms,a85_p => a856_rest =>
        with_split_copies(30n,826n,NormAdm(n,U,m,g),Bridge.LocalConditions(n,U,m,normalize_code(n,U,tab,root)),a856_rest,a30_r => a826_rest =>
          with_split_copies(812n,14n,NormAdm(n,U,m,g),Bridge.LocalConditions(n,U,m,normalize_code(n,U,tab,root)),a826_rest,a812_k => a14_m =>
            with_split_copies(4n,58n,Bridge.LocalIsModel(n,U,m,g),Bridge.LocalConditions(n,U,m,normalize_code(n,U,tab,root)),m62_rest,m4_p => m58_rest =>
              with_split_copies(4n,54n,Bridge.LocalIsModel(n,U,m,g),Bridge.LocalConditions(n,U,m,normalize_code(n,U,tab,root)),m58_rest,m4_r => m54_rest =>
                with_split_copies(51n,3n,Bridge.LocalIsModel(n,U,m,g),Bridge.LocalConditions(n,U,m,normalize_code(n,U,tab,root)),m54_rest,m51_k => m3_m =>
                  local_conditions_go(n,U,m,wf,sup,g,tab,root,aligned,
                    a85_p,a30_r,a812_k,a14_m,bti1,bti2,m_inh,m4_p,m4_r,m51_k,m3_m,iws)))))))

# [proof->req~clafer-structural-satisfaction~1]
def normalize_satisfies(+n: Nat, -U: Data, +m: Core.Core<n>,
    +wf: Core.WellFormed<n,m>, +sup: Core.Supported<n,m>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>,
    +tab: ModelTable<n,U>, +root: U, +aligned: TableAligned(n,U,m,g,tab),
    glob: Bridge.GlobalConditions(n,U,m,normalize_code(n,U,tab,root)),
    adms: Structural.Copies(941n,NormAdm(n,U,m,g)),
    bti1: BatchTableInputs(n,U,tab),
    bti2: BatchTableInputs(n,U,tab),
    models: Structural.Copies(63n,Bridge.LocalIsModel(n,U,m,g)),
    iws: Structural.Copies(16n,LocalInverseWitnesses(n,U,m,g))) ->
    Structural.StructuralSatisfies<n,U,m,normalize_code(n,U,tab,root)>:
  Bridge.structural_split_of(n,U,m,normalize_code(n,U,tab,root),
    normalize_typed(n,U,m,g,tab,root,aligned),
    glob,
    local_conditions(n,U,m,wf,sup,g,tab,root,aligned,adms,bti1,bti2,models,iws))
