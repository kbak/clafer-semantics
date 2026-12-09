import Base
import ../structure/Raw.bend as Raw
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram

# Raw observational equality compares every retained datum and every typed
# declaration. It ignores proof certificates and malformed predicate markings.
# [impl->req~formalcd-metamodel-realization~1]
def Same(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, -Id: Data,
    first: Raw.Raw<S,A,R,V,E,Id>, second: Raw.Raw<S,A,R,V,E,Id>) -> Type:
  match first second:
    case Raw.Raw{Diagram.Object{Graph.Shape{fs,ft},fl,P,pe},fm} Raw.Raw{Diagram.Object{Graph.Shape{gs,gt},gl,Q,qe},gm}:
      (Fn.Same(E,V,fs,gs) & Fn.Same(E,V,ft,gt)) &
      ((Fn.Same(V,Name.Name,Metadata.class_names(V,E,Id,fm),Metadata.class_names(V,E,Id,gm)) &
        Fn.Same(E,Name.Name,Metadata.map_names(V,E,Id,fm),Metadata.map_names(V,E,Id,gm))) &
       (Fn.Same(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,fm),Metadata.annotations(V,E,Id,gm)) &
        Fn.Same(E,Metadata.Mode,Metadata.modes(V,E,Id,fm),Metadata.modes(V,E,Id,gm)))) &
      ((@+p: S -> @+b: Graph.Code<A(p),R(p),V,E> -> Diagram.Declared(S,A,R,arity,V,E,Graph.Shape{fs,ft},P,p,b) -> Q(p,b)) &
       (@+p: S -> @+b: Graph.Code<A(p),R(p),V,E> -> Diagram.Declared(S,A,R,arity,V,E,Graph.Shape{gs,gt},Q,p,b) -> P(p,b)))
