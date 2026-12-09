import Base
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/pushout/Bank.bend as Bank
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/referent/Graph.bend as Referent
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../vocabulary/Code.bend as Vocabulary
import ../structure/Arrow.bend as Arrow
import ../structure/Raw.bend as Raw
import ../structure/Metadata.bend as Metadata
import ./Representative.bend as Representative
import ./Metadata.bend as Descend

# The symbol is fixed in the type, and the actual declaration index is retained.
def image_member(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                 -V: Data, -E: Data, -W: Data, -F: Data, -J: @p: S -> Data,
                 +bank: Bank.Code<S,A,R,V,E,J>, +map: Graph.Code<V,E,W,F>, -p: S,
                 +b: Graph.Code<A(p),R(p),V,E>, +c: Graph.Code<A(p),R(p),W,F>,
                 member: Bank.Member(S,A,R,V,E,J,bank,p,b),
                 same: Graph.Same(A(p),R(p),W,F,Graph.compose(A(p),R(p),V,E,W,F,b,map),c)) ->
    Bank.Member(S,A,R,W,F,J,Bank.translate(S,A,R,V,E,W,F,J,bank,map),p,c):
  match bank map:
    case Bank.Code{bv,be} Graph.Code{Fn.Code{mv},Fn.Code{me}}:
      match member:
        case (i,original):
          +i: J(p) = i
          (i,Graph.trans(A(p),R(p),W,F,
            Bank.binding(S,A,R,W,F,J,Bank.translate(S,A,R,V,E,W,F,J,bank,map),p,i),
            Graph.compose(A(p),R(p),V,E,W,F,b,map),c,
            Graph.post_cong(A(p),R(p),V,E,W,F,Bank.binding(S,A,R,V,E,J,bank,p,i),b,map,original),same))

def finish(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
           -V: Data, -E: Data, -W: Data, -F: Data, -J: @p: S -> Data,
           +bank: Bank.Code<S,A,R,V,E,J>, +map: Graph.Code<V,E,W,F>, -p: S,
           +project: Graph.Code<A(p),R(p),Arity.Unary,Unit>,
           +source: Graph.Shape<V,E>, +target: Graph.Shape<W,F>, +edge: E, -h: F,
           image_eq: Fn.At(E,F,Graph.edge_code(V,E,W,F,map),edge,h),
           member: Bank.Member(S,A,R,V,E,J,bank,p,Graph.compose(A(p),R(p),Arity.Unary,Unit,V,E,project,Arrow.binding(V,E,source,edge))),
           result: &mapped: F -> (Fn.At(E,F,Graph.edge_code(V,E,W,F,map),edge,mapped) &
             Graph.Same(A(p),R(p),W,F,
               Graph.compose(A(p),R(p),V,E,W,F,Graph.compose(A(p),R(p),Arity.Unary,Unit,V,E,project,Arrow.binding(V,E,source,edge)),map),
               Graph.compose(A(p),R(p),Arity.Unary,Unit,W,F,project,Arrow.binding(W,F,target,mapped))))) ->
    Bank.Member(S,A,R,W,F,J,Bank.translate(S,A,R,V,E,W,F,J,bank,map),p,
      Graph.compose(A(p),R(p),Arity.Unary,Unit,W,F,project,Arrow.binding(W,F,target,h))):
  match map:
    case Graph.Code{mv,Fn.Code{me}}:
      match result:
        case (mapped,(eq,same)):
          +mapped: F = mapped
          +path: {mapped == h : F} = Equal.trans(F,mapped,me(edge),h,eq,Equal.sym(F,h,me(edge),image_eq))
          %path : Bank.Member(S,A,R,W,F,J,Bank.translate(S,A,R,V,E,W,F,J,bank,map),p,
            Graph.compose(A(p),R(p),Arity.Unary,Unit,W,F,project,Arrow.binding(W,F,target,_)))
          image_member(S,A,R,V,E,W,F,J,bank,map,p,
            Graph.compose(A(p),R(p),Arity.Unary,Unit,V,E,project,Arrow.binding(V,E,source,edge)),
            Graph.compose(A(p),R(p),Arity.Unary,Unit,W,F,project,Arrow.binding(W,F,target,mapped)),member,same)

# An already-effective original default is translated along the actual label map.
# The supplied equality identifies its returned arrow with the requested target.
# [proof->req~formalcd-referent-descent~1]
def transfer(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
             -V: Data, -E: Data, -W: Data, -F: Data, -J: @p: S -> Data,
             +bank: Bank.Code<S,A,R,V,E,J>, -p: S, +project: Graph.Code<A(p),R(p),Arity.Unary,Unit>,
             +source: Graph.Shape<V,E>, +target: Graph.Shape<W,F>, +map: Graph.Code<V,E,W,F>, +edge: E, -h: F,
             image_eq: Fn.At(E,F,Graph.edge_code(V,E,W,F,map),edge,h),
             member: Bank.Member(S,A,R,V,E,J,bank,p,Graph.compose(A(p),R(p),Arity.Unary,Unit,V,E,project,Arrow.binding(V,E,source,edge))),
             project_live: Graph.Realizes(A(p),R(p),Arity.Unary,Unit,project), map_live: Graph.Valid(V,E,W,F,source,target,map)) ->
    Bank.Member(S,A,R,W,F,J,Bank.translate(S,A,R,V,E,W,F,J,bank,map),p,
      Graph.compose(A(p),R(p),Arity.Unary,Unit,W,F,project,Arrow.binding(W,F,target,h))):
  finish(S,A,R,V,E,W,F,J,bank,map,p,project,source,target,edge,h,image_eq,member,
    Arrow.embedded_translated(A(p),R(p),V,E,W,F,project,source,target,map,edge,project_live,map_live))

def membership(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
               -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, -J: @p: S -> Data,
               -shape: Graph.Shape<V,E>, +bank: Bank.Code<S,A,R,V,E,J>, -p: S, +binding: Graph.Code<A(p),R(p),V,E>,
               dec: Diagram.Declared(S,A,R,arity,V,E,shape,Bank.Member(S,A,R,V,E,J,bank),p,binding)) -> Bank.Member(S,A,R,V,E,J,bank,p,binding):
  match dec:
    case (valid,member): member

# [proof->req~formalcd-referent-descent~1]
def inclusion_at(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
              -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
              -V: Data, -E: Data, -CV: Data, -CE: Data, -W: Data, -F: Data, -J: @p: S -> Data, -Id: Data,
              +vocabulary: Vocabulary.Code<S,A,R,include>, +source: Graph.Shape<V,E>, +metadata: Metadata.Code<V,E,Id>,
              +vertices: Image.Code<V,CV,W>, +edges: Image.Code<E,CE,F>, +bank: Bank.Code<S,A,R,V,E,J>, +h: F,
              selected: Representative.At<E,CE,F,edges,h>,
              source_rule: @+e: E -> Metadata.ModeAt(V,E,Id,metadata,e,Metadata.Inclusion{}) ->
                Diagram.Declared(S,A,R,arity,V,E,source,Bank.Member(S,A,R,V,E,J,bank),include(Builtin.Inclusion{}),Arrow.inclusion(S,A,R,include,V,E,vocabulary,source,e)),
              project_at: Vocabulary.At<S,A,R,arity,include,vocabulary,Builtin.Inclusion{}>,
              target_at: Vocabulary.At<S,A,R,arity,include,vocabulary,Builtin.Inclusion{}>,
              target_live: Graph.ShapeValid(W,F,Referent.shape(V,E,CV,CE,W,F,source,vertices,edges)),
              map_live: Graph.Valid(V,E,W,F,source,Referent.shape(V,E,CV,CE,W,F,source,vertices,edges),Referent.label(V,E,CV,CE,W,F,vertices,edges)),
              given: Metadata.ModeAt(W,F,Id,Descend.descend(V,E,CV,CE,W,F,Id,vertices,edges,metadata),h,Metadata.Inclusion{})) ->
    Diagram.Declared(S,A,R,arity,W,F,Referent.shape(V,E,CV,CE,W,F,source,vertices,edges),
      Bank.Member(S,A,R,W,F,J,Bank.translate(S,A,R,V,E,W,F,J,bank,Referent.label(V,E,CV,CE,W,F,vertices,edges))),
      include(Builtin.Inclusion{}),Arrow.inclusion(S,A,R,include,W,F,vocabulary,Referent.shape(V,E,CV,CE,W,F,source,vertices,edges),h)):
  match metadata edges:
    case Metadata.Code{names,maps,annotations,Fn.Code{mode}} Image.Code{Fn.Code{labels},embed,Fn.Code{rep}}:
      match selected project_at:
        case Representative.At{e,exact,label_eq} Vocabulary.At{shape,pv,lv,lp,pl}:
          (Arrow.inclusion_valid(S,A,R,arity,include,W,F,vocabulary,Referent.shape(V,E,CV,CE,W,F,source,vertices,edges),h,target_at,target_live),
           transfer(S,A,R,V,E,W,F,J,bank,include(Builtin.Inclusion{}),Vocabulary.project(S,A,R,include,vocabulary,Builtin.Inclusion{}),
                 source,Referent.shape(V,E,CV,CE,W,F,source,vertices,edges),Referent.label(V,E,CV,CE,W,F,vertices,edges),e,h,
                 Equal.sym(F,labels(e),h,label_eq),membership(S,A,R,arity,V,E,J,source,bank,include(Builtin.Inclusion{}),Arrow.inclusion(S,A,R,include,V,E,vocabulary,source,e),
                 source_rule(e,Representative.transport(E,x => {mode(x) == Metadata.Inclusion{} : Metadata.Mode},rep(h),e,Equal.sym(E,e,rep(h),exact),given))),
                 Graph.realizes(A(include(Builtin.Inclusion{})),R(include(Builtin.Inclusion{})),Arity.Unary,Unit,
                   arity(include(Builtin.Inclusion{})),Arity.unary(),Vocabulary.project(S,A,R,include,vocabulary,Builtin.Inclusion{}),pv),map_live))

# [proof->req~formalcd-referent-descent~1]
def ordinary_at(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
              -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
              -V: Data, -E: Data, -CV: Data, -CE: Data, -W: Data, -F: Data, -J: @p: S -> Data, -Id: Data,
              +vocabulary: Vocabulary.Code<S,A,R,include>, +source: Graph.Shape<V,E>, +metadata: Metadata.Code<V,E,Id>,
              +vertices: Image.Code<V,CV,W>, +edges: Image.Code<E,CE,F>, +bank: Bank.Code<S,A,R,V,E,J>, +h: F,
              selected: Representative.At<E,CE,F,edges,h>,
              source_rule: @+e: E -> Metadata.ModeAt(V,E,Id,metadata,e,Metadata.Ordinary{}) ->
                Diagram.Declared(S,A,R,arity,V,E,source,Bank.Member(S,A,R,V,E,J,bank),include(Builtin.SetValued{}),Arrow.set_valued(S,A,R,include,V,E,vocabulary,source,e)),
              project_at: Vocabulary.At<S,A,R,arity,include,vocabulary,Builtin.SetValued{}>,
              target_at: Vocabulary.At<S,A,R,arity,include,vocabulary,Builtin.SetValued{}>,
              target_live: Graph.ShapeValid(W,F,Referent.shape(V,E,CV,CE,W,F,source,vertices,edges)),
              map_live: Graph.Valid(V,E,W,F,source,Referent.shape(V,E,CV,CE,W,F,source,vertices,edges),Referent.label(V,E,CV,CE,W,F,vertices,edges)),
              given: Metadata.ModeAt(W,F,Id,Descend.descend(V,E,CV,CE,W,F,Id,vertices,edges,metadata),h,Metadata.Ordinary{})) ->
    Diagram.Declared(S,A,R,arity,W,F,Referent.shape(V,E,CV,CE,W,F,source,vertices,edges),
      Bank.Member(S,A,R,W,F,J,Bank.translate(S,A,R,V,E,W,F,J,bank,Referent.label(V,E,CV,CE,W,F,vertices,edges))),
      include(Builtin.SetValued{}),Arrow.set_valued(S,A,R,include,W,F,vocabulary,Referent.shape(V,E,CV,CE,W,F,source,vertices,edges),h)):
  match metadata edges:
    case Metadata.Code{names,maps,annotations,Fn.Code{mode}} Image.Code{Fn.Code{labels},embed,Fn.Code{rep}}:
      match selected project_at:
        case Representative.At{e,exact,label_eq} Vocabulary.At{shape,pv,lv,lp,pl}:
          (Arrow.set_valued_valid(S,A,R,arity,include,W,F,vocabulary,Referent.shape(V,E,CV,CE,W,F,source,vertices,edges),h,target_at,target_live),
           transfer(S,A,R,V,E,W,F,J,bank,include(Builtin.SetValued{}),Vocabulary.project(S,A,R,include,vocabulary,Builtin.SetValued{}),
                 source,Referent.shape(V,E,CV,CE,W,F,source,vertices,edges),Referent.label(V,E,CV,CE,W,F,vertices,edges),e,h,
                 Equal.sym(F,labels(e),h,label_eq),membership(S,A,R,arity,V,E,J,source,bank,include(Builtin.SetValued{}),Arrow.set_valued(S,A,R,include,V,E,vocabulary,source,e),
                 source_rule(e,Representative.transport(E,x => {mode(x) == Metadata.Ordinary{} : Metadata.Mode},rep(h),e,Equal.sym(E,e,rep(h),exact),given))),
                 Graph.realizes(A(include(Builtin.SetValued{})),R(include(Builtin.SetValued{})),Arity.Unary,Unit,
                   arity(include(Builtin.SetValued{})),Arity.unary(),Vocabulary.project(S,A,R,include,vocabulary,Builtin.SetValued{}),pv),map_live))

# Resources all certify the same images, vocabulary maps and target shape.
type Inputs<-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
            -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
            -V: Data, -E: Data, -CV: Data, -CE: Data, -W: Data, -F: Data,
            -vocabulary: Vocabulary.Code<S,A,R,include>, -source: Graph.Shape<V,E>, -fe: Fn.Code<E,CE>,
            -vertices: Image.Code<V,CV,W>, -edges: Image.Code<E,CE,F>> is Type:
  Inputs{
    inclusion_rep: Image.Valid<E,CE,F,fe,edges>, ordinary_rep: Image.Valid<E,CE,F,fe,edges>,
    inclusion_project: Vocabulary.At<S,A,R,arity,include,vocabulary,Builtin.Inclusion{}>,
    inclusion_target: Vocabulary.At<S,A,R,arity,include,vocabulary,Builtin.Inclusion{}>,
    ordinary_project: Vocabulary.At<S,A,R,arity,include,vocabulary,Builtin.SetValued{}>,
    ordinary_target: Vocabulary.At<S,A,R,arity,include,vocabulary,Builtin.SetValued{}>,
    inclusion_shape: Graph.ShapeValid(W,F,Referent.shape(V,E,CV,CE,W,F,source,vertices,edges)),
    ordinary_shape: Graph.ShapeValid(W,F,Referent.shape(V,E,CV,CE,W,F,source,vertices,edges)),
    inclusion_map: Graph.Valid(V,E,W,F,source,Referent.shape(V,E,CV,CE,W,F,source,vertices,edges),Referent.label(V,E,CV,CE,W,F,vertices,edges)),
    ordinary_map: Graph.Valid(V,E,W,F,source,Referent.shape(V,E,CV,CE,W,F,source,vertices,edges),Referent.label(V,E,CV,CE,W,F,vertices,edges))}

# [proof->req~formalcd-referent-descent~1]
def descend(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
            -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
            -V: Data, -E: Data, -CV: Data, -CE: Data, -W: Data, -F: Data, -J: @p: S -> Data, -Id: Data,
            +vocabulary: Vocabulary.Code<S,A,R,include>, +source: Graph.Shape<V,E>, +metadata: Metadata.Code<V,E,Id>,
            +fe: Fn.Code<E,CE>, +vertices: Image.Code<V,CV,W>, +edges: Image.Code<E,CE,F>, +bank: Bank.Code<S,A,R,V,E,J>,
            inputs: Inputs<S,A,R,arity,include,V,E,CV,CE,W,F,vocabulary,source,fe,vertices,edges>,
            defaults: Raw.Defaults<S,A,R,arity,include,V,E,Id,vocabulary,source,Bank.Member(S,A,R,V,E,J,bank),metadata>) ->
    Raw.Defaults<S,A,R,arity,include,W,F,Id,vocabulary,Referent.shape(V,E,CV,CE,W,F,source,vertices,edges),
      Bank.Member(S,A,R,W,F,J,Bank.translate(S,A,R,V,E,W,F,J,bank,Referent.label(V,E,CV,CE,W,F,vertices,edges))),
      Descend.descend(V,E,CV,CE,W,F,Id,vertices,edges,metadata)>:
  match inputs defaults:
    case Inputs{ir,orr,ip,it,op,ot,ish,osh,im,om} Raw.Defaults{inclusion,ordinary}:
      Raw.Defaults{
        h => given => inclusion_at(S,A,R,arity,include,V,E,CV,CE,W,F,J,Id,vocabulary,source,metadata,vertices,edges,bank,h,
          Representative.pick(E,CE,F,fe,edges,ir,h),inclusion,ip,it,ish,im,given),
        h => given => ordinary_at(S,A,R,arity,include,V,E,CV,CE,W,F,J,Id,vocabulary,source,metadata,vertices,edges,bank,h,
          Representative.pick(E,CE,F,fe,edges,orr,h),ordinary,op,ot,osh,om,given)}
