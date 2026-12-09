import Base
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/pushout/Bank.bend as Bank
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/referent/Graph.bend as Referent
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../vocabulary/Code.bend as Vocabulary
import ../structure/Raw.bend as Raw
import ../structure/Supported.bend as Supported
import ../structure/Metadata.bend as Metadata
import ./Metadata.bend as Descend
import ./Naming.bend as Naming
import ./Defaults.bend as Defaults

# The returned object contains exactly the translated bank and actual descended
# metadata. Certified bank membership adds neither closure nor missing defaults.
# [impl->req~formalcd-referent-descent~1]
def raw(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
        -arity: @p: S -> Graph.Shape<A(p),R(p)>,
        -V: Data, -E: Data, -CV: Data, -CE: Data, -W: Data, -F: Data, -J: @p: S -> Data, -Id: Data,
        +source: Graph.Shape<V,E>, +metadata: Metadata.Code<V,E,Id>,
        +vertices: Image.Code<V,CV,W>, +edges: Image.Code<E,CE,F>, +bank: Bank.Code<S,A,R,V,E,J>,
        target_live: Graph.ShapeValid(W,F,Referent.shape(V,E,CV,CE,W,F,source,vertices,edges)),
        translated_valid: Bank.Valid(S,A,R,arity,W,F,J,Referent.shape(V,E,CV,CE,W,F,source,vertices,edges),
          Bank.translate(S,A,R,V,E,W,F,J,bank,Referent.label(V,E,CV,CE,W,F,vertices,edges)))) -> Raw.Raw<S,A,R,W,F,Id>:
  Raw.Raw{Bank.object(S,A,R,arity,W,F,J,Referent.shape(V,E,CV,CE,W,F,source,vertices,edges),target_live,
    Bank.Certified{Bank.translate(S,A,R,V,E,W,F,J,bank,Referent.label(V,E,CV,CE,W,F,vertices,edges)),translated_valid}),
    Descend.descend(V,E,CV,CE,W,F,Id,vertices,edges,metadata)}

# Public construction certifies vocabulary compatibility and the original bank.
# Incidence and metadata consistency remain explicit, independent obligations.
# [impl->req~formalcd-referent-descent~1]
def build(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
          -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
          -V: Data, -E: Data, -CV: Data, -CE: Data, -W: Data, -F: Data, -J: @p: S -> Data, -Id: Data,
          +vocabulary: Vocabulary.Code<S,A,R,include>, +registry: Metadata.Registry<Id>,
          +source: Graph.Shape<V,E>, +metadata: Metadata.Code<V,E,Id>, +fv: Fn.Code<V,CV>, +fe: Fn.Code<E,CE>,
          +vertices: Image.Code<V,CV,W>, +edges: Image.Code<E,CE,F>, +bank: Bank.Code<S,A,R,V,E,J>,
          supported: Vocabulary.Valid<S,A,R,arity,include,vocabulary>, signature: Diagram.Signature<S,A,R,arity>,
          original_valid: Bank.Valid(S,A,R,arity,V,E,J,source,bank),
          graph_inputs: Referent.Inputs<V,E,CV,CE,W,F,source,fv,fe,vertices,edges>,
          target_live: Graph.ShapeValid(W,F,Referent.shape(V,E,CV,CE,W,F,source,vertices,edges)),
          compatible: Descend.Compatible<V,E,CV,CE,Id,fv,fe,metadata>,
          naming_inputs: Naming.Inputs<V,E,CV,CE,W,F,fv,fe,vertices,edges>,
          source_naming: Naming.SourceNaming<V,E,CV,Id,fv,registry,metadata>,
          default_inputs: Defaults.Inputs<S,A,R,arity,include,V,E,CV,CE,W,F,vocabulary,source,fe,vertices,edges>,
          source_defaults: Raw.Defaults<S,A,R,arity,include,V,E,Id,vocabulary,source,Bank.Member(S,A,R,V,E,J,bank),metadata>) ->
    Supported.CD<S,A,R,arity,include,W,F,Id,registry,vocabulary>:
  Supported.Supported{supported,Raw.CD{
    raw(S,A,R,arity,V,E,CV,CE,W,F,J,Id,source,metadata,vertices,edges,bank,target_live,
      Bank.translate_valid(S,A,R,arity,V,E,W,F,J,source,Referent.shape(V,E,CV,CE,W,F,source,vertices,edges),bank,
        Referent.label(V,E,CV,CE,W,F,vertices,edges),signature,original_valid,
        Referent.label_valid(V,E,CV,CE,W,F,source,fv,fe,vertices,edges,graph_inputs))),
    (Naming.descend(V,E,CV,CE,W,F,Id,fv,fe,vertices,edges,registry,metadata,naming_inputs,source_naming),
     Defaults.descend(S,A,R,arity,include,V,E,CV,CE,W,F,J,Id,vocabulary,source,metadata,fe,vertices,edges,bank,default_inputs,source_defaults))}}
