import Base
import ./Metadata.bend as Preservation
import ../structure/Metadata.bend as Metadata
import ../structure/Raw.bend as Raw
import ../structure/Supported.bend as Supported
import ../vocabulary/Code.bend as Vocabulary
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram

# Adopted specialization of B.4 Definition 10: the DP map is retained intact.
# Metadata preservation adds no injectivity or declaration-reflection condition.
# [impl->req~formalcd-morphisms~1]
type Hom<-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
         -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, -W: Data, -F: Data, -Id: Data,
         -source: Graph.Shape<V,E>, -target: Graph.Shape<W,F>,
         -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
         -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type,
         -source_metadata: Metadata.Code<V,E,Id>, -target_metadata: Metadata.Code<W,F,Id>> is Type:
  Hom{dp: Diagram.Hom<S,A,R,arity,V,E,W,F,source,target,P,Q>,
      metadata: Preservation.Preserves<V,E,W,F,Id,source_metadata,target_metadata,
        Diagram.underlying(S,A,R,arity,V,E,W,F,source,target,P,Q,dp)>}

# [impl->req~formalcd-morphisms~1]
def forget(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
           -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, -W: Data, -F: Data, -Id: Data,
           -source: Graph.Shape<V,E>, -target: Graph.Shape<W,F>,
           -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
           -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type,
           -source_metadata: Metadata.Code<V,E,Id>, -target_metadata: Metadata.Code<W,F,Id>,
           f: Hom<S,A,R,arity,V,E,W,F,Id,source,target,P,Q,source_metadata,target_metadata>) ->
    Diagram.Hom<S,A,R,arity,V,E,W,F,source,target,P,Q>:
  match f:
    case Hom{dp,metadata}: dp

def code(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
         -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, -W: Data, -F: Data, -Id: Data,
         -source: Graph.Shape<V,E>, -target: Graph.Shape<W,F>,
         -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
         -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type,
         -source_metadata: Metadata.Code<V,E,Id>, -target_metadata: Metadata.Code<W,F,Id>,
         f: Hom<S,A,R,arity,V,E,W,F,Id,source,target,P,Q,source_metadata,target_metadata>) -> Graph.Code<V,E,W,F>:
  Diagram.underlying(S,A,R,arity,V,E,W,F,source,target,P,Q,
    forget(S,A,R,arity,V,E,W,F,Id,source,target,P,Q,source_metadata,target_metadata,f))

# Full map equality ignores metadata and validity proof certificates.
# [impl->req~formalcd-morphisms~1]
def Same(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
         -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, -W: Data, -F: Data, -Id: Data,
         -source: Graph.Shape<V,E>, -target: Graph.Shape<W,F>,
         -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
         -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type,
         -source_metadata: Metadata.Code<V,E,Id>, -target_metadata: Metadata.Code<W,F,Id>,
         f: Hom<S,A,R,arity,V,E,W,F,Id,source,target,P,Q,source_metadata,target_metadata>,
         g: Hom<S,A,R,arity,V,E,W,F,Id,source,target,P,Q,source_metadata,target_metadata>) -> Type:
  Graph.Same(V,E,W,F,code(S,A,R,arity,V,E,W,F,Id,source,target,P,Q,source_metadata,target_metadata,f),
    code(S,A,R,arity,V,E,W,F,Id,source,target,P,Q,source_metadata,target_metadata,g))

# [impl->req~formalcd-morphisms~1]
def identity(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
             -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, -Id: Data,
             +source: Graph.Shape<V,E>, -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
             +metadata: Metadata.Code<V,E,Id>) -> Hom<S,A,R,arity,V,E,V,E,Id,source,source,P,P,metadata,metadata>:
  Hom{Diagram.identity(S,A,R,arity,V,E,source,P),Preservation.identity(V,E,Id,metadata)}

# [impl->req~formalcd-morphisms~1]
def compose(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
            -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Id: Data,
            +source: Graph.Shape<V,E>, +middle: Graph.Shape<W,F>, +target: Graph.Shape<U,G>,
            -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
            -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type,
            -T: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
            +source_metadata: Metadata.Code<V,E,Id>, +middle_metadata: Metadata.Code<W,F,Id>, +target_metadata: Metadata.Code<U,G,Id>,
            f: Hom<S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,source_metadata,middle_metadata>,
            g: Hom<S,A,R,arity,W,F,U,G,Id,middle,target,Q,T,middle_metadata,target_metadata>) ->
    Hom<S,A,R,arity,V,E,U,G,Id,source,target,P,T,source_metadata,target_metadata>:
  match f g:
    case Hom{Diagram.Hom{fc,fv,fp},fm} Hom{Diagram.Hom{gc,gv,gp},gm}:
      Hom{Diagram.compose(S,A,R,arity,V,E,W,F,U,G,source,middle,target,P,Q,T,Diagram.Hom{fc,fv,fp},Diagram.Hom{gc,gv,gp}),
        Preservation.compose(V,E,W,F,U,G,Id,source_metadata,middle_metadata,target_metadata,fc,gc,fm,gm)}

# The public object boundary requires independently certified CDs at one registry
# and vocabulary. The unbundled algebra above applies to their unchanged data.
# [impl->req~formalcd-morphisms~1]
def BetweenRaw(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
            -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
            -V: Data, -E: Data, -W: Data, -F: Data, -Id: Data,
            -registry: Metadata.Registry<Id>, -vocabulary: Vocabulary.Code<S,A,R,include>,
            source: Raw.CD<S,A,R,arity,include,V,E,Id,registry,vocabulary>,
            target: Raw.CD<S,A,R,arity,include,W,F,Id,registry,vocabulary>) -> Type:
  match source target:
    case Raw.CD{Raw.Raw{Diagram.Object{ss,sv,P,pe},sm},sw} Raw.CD{Raw.Raw{Diagram.Object{ts,tv,Q,qe},tm},tw}:
      Hom<S,A,R,arity,V,E,W,F,Id,ss,ts,P,Q,sm,tm>

# [proof->req~formalcd-morphisms~1]
def identity_raw(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                     -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
                     -V: Data, -E: Data, -Id: Data,
                     -registry: Metadata.Registry<Id>, -vocabulary: Vocabulary.Code<S,A,R,include>,
                     source: Raw.CD<S,A,R,arity,include,V,E,Id,registry,vocabulary>) ->
    BetweenRaw(S,A,R,arity,include,V,E,V,E,Id,registry,vocabulary,source,source):
  match source:
    case Raw.CD{Raw.Raw{Diagram.Object{ss,sv,P,pe},sm},sw}:
      identity(S,A,R,arity,V,E,Id,ss,P,sm)

# [proof->req~formalcd-morphisms~1]
def compose_raw(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                    -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
                    -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Id: Data,
                    -registry: Metadata.Registry<Id>, -vocabulary: Vocabulary.Code<S,A,R,include>,
                    source: Raw.CD<S,A,R,arity,include,V,E,Id,registry,vocabulary>,
                    middle: Raw.CD<S,A,R,arity,include,W,F,Id,registry,vocabulary>,
                    target: Raw.CD<S,A,R,arity,include,U,G,Id,registry,vocabulary>,
                    f: BetweenRaw(S,A,R,arity,include,V,E,W,F,Id,registry,vocabulary,source,middle),
                    g: BetweenRaw(S,A,R,arity,include,W,F,U,G,Id,registry,vocabulary,middle,target)) ->
    BetweenRaw(S,A,R,arity,include,V,E,U,G,Id,registry,vocabulary,source,target):
  match source middle target:
    case Raw.CD{Raw.Raw{Diagram.Object{ss,sv,P,pe},sm},sw} Raw.CD{Raw.Raw{Diagram.Object{ms,mv,Q,qe},mm},mw} Raw.CD{Raw.Raw{Diagram.Object{ts,tv,T,te},tm},tw}:
      compose(S,A,R,arity,V,E,W,F,U,G,Id,ss,ms,ts,P,Q,T,sm,mm,tm,f,g)

# Public morphisms retain a compatibility certificate for their fixed vocabulary.
# [impl->req~formalcd-morphisms~1]
def Between(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
            -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
            -V: Data, -E: Data, -W: Data, -F: Data, -Id: Data,
            -registry: Metadata.Registry<Id>, -vocabulary: Vocabulary.Code<S,A,R,include>,
            source: Supported.CD<S,A,R,arity,include,V,E,Id,registry,vocabulary>,
            target: Supported.CD<S,A,R,arity,include,W,F,Id,registry,vocabulary>) -> Type:
  match source target:
    case Supported.Supported{sv,sd} Supported.Supported{tv,td}:
      BetweenRaw(S,A,R,arity,include,V,E,W,F,Id,registry,vocabulary,sd,td)

# [proof->req~formalcd-morphisms~1]
def identity_between(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                     -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
                     -V: Data, -E: Data, -Id: Data,
                     -registry: Metadata.Registry<Id>, -vocabulary: Vocabulary.Code<S,A,R,include>,
                     source: Supported.CD<S,A,R,arity,include,V,E,Id,registry,vocabulary>) ->
    Between(S,A,R,arity,include,V,E,V,E,Id,registry,vocabulary,source,source):
  match source:
    case Supported.Supported{valid,raw}: identity_raw(S,A,R,arity,include,V,E,Id,registry,vocabulary,raw)

# [proof->req~formalcd-morphisms~1]
def compose_between(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                    -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
                    -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Id: Data,
                    -registry: Metadata.Registry<Id>, -vocabulary: Vocabulary.Code<S,A,R,include>,
                    source: Supported.CD<S,A,R,arity,include,V,E,Id,registry,vocabulary>,
                    middle: Supported.CD<S,A,R,arity,include,W,F,Id,registry,vocabulary>,
                    target: Supported.CD<S,A,R,arity,include,U,G,Id,registry,vocabulary>,
                    f: Between(S,A,R,arity,include,V,E,W,F,Id,registry,vocabulary,source,middle),
                    g: Between(S,A,R,arity,include,W,F,U,G,Id,registry,vocabulary,middle,target)) ->
    Between(S,A,R,arity,include,V,E,U,G,Id,registry,vocabulary,source,target):
  match source middle target:
    case Supported.Supported{sv,sd} Supported.Supported{mv,md} Supported.Supported{tv,td}:
      compose_raw(S,A,R,arity,include,V,E,W,F,U,G,Id,registry,vocabulary,sd,md,td,f,g)
