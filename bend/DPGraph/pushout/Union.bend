import Base
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ./Bank.bend as Bank

# B.4 Definition 9 and the abstract B.5 construction: exactly two images.
# Tags witness origin; equality still compares all vertices and all edges.
type Choice<-L: Type, -R: Type> is Type:
  Left{value: L}
  Right{value: R}

# [impl->req~dpgraph-pushout-data~1]
def Member(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -J: @p: S -> Data, -K: @p: S -> Data,
                +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>, +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>, p: S, b: Graph.Code<A(p),R(p),U,G>) -> Type:
  Choice<Bank.Member(S,A,R,U,G,J,Bank.translate(S,A,R,V,E,U,G,J,left,lc),p,b),Bank.Member(S,A,R,U,G,K,Bank.translate(S,A,R,W,F,U,G,K,right,rc),p,b)>

# [proof->req~dpgraph-pushout-data~1]
def extensional(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -J: @p: S -> Data, -K: @p: S -> Data,
                +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>, +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>, +p: S, +b: Graph.Code<A(p),R(p),U,G>, +c: Graph.Code<A(p),R(p),U,G>,
                  same: Graph.Same(A(p),R(p),U,G,b,c), member: Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc)(p,b)) -> Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc)(p,c):
  match member:
    case Left{value}:
      Left{Bank.extensional(S,A,R,U,G,J,Bank.translate(S,A,R,V,E,U,G,J,left,lc),p,b,c,same,value)}
    case Right{value}:
      Right{Bank.extensional(S,A,R,U,G,K,Bank.translate(S,A,R,W,F,U,G,K,right,rc),p,b,c,same,value)}

# Both introduction rules retain the supplied original declaration index.
def left_member(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -J: @p: S -> Data, -K: @p: S -> Data,
                +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>, +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>, +p: S, +b: Graph.Code<A(p),R(p),V,E>, member: Bank.Member(S,A,R,V,E,J,left,p,b)) ->
    Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc)(p,Graph.compose(A(p),R(p),V,E,U,G,b,lc)):
  match left lc:
    case Bank.Code{v,e} Graph.Code{Fn.Code{fv},Fn.Code{fe}}:
      match member:
        case (+i,same):
          Left{(i,Graph.post_cong(A(p),R(p),V,E,U,G,Bank.binding(S,A,R,V,E,J,left,p,i),b,lc,same))}

def right_member(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -J: @p: S -> Data, -K: @p: S -> Data,
                +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>, +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>, +p: S, +b: Graph.Code<A(p),R(p),W,F>, member: Bank.Member(S,A,R,W,F,K,right,p,b)) ->
    Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc)(p,Graph.compose(A(p),R(p),W,F,U,G,b,rc)):
  match right rc:
    case Bank.Code{v,e} Graph.Code{Fn.Code{fv},Fn.Code{fe}}:
      match member:
        case (+i,same):
          Right{(i,Graph.post_cong(A(p),R(p),W,F,U,G,Bank.binding(S,A,R,W,F,K,right,p,i),b,rc,same))}

# [proof->req~dpgraph-pushout-data~1]
# [proof->req~formula-translation~1]
def left_preserves(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -J: @p: S -> Data, -K: @p: S -> Data,
                +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>, +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
                      +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +point: Graph.Shape<U,G>,
                      signature: Diagram.Signature<S,A,R,arity>, valid: Graph.Valid(V,E,U,G,ls,point,lc),
                      +p: S, +b: Graph.Code<A(p),R(p),V,E>, dec: Diagram.Declared(S,A,R,arity,V,E,ls,Bank.Member(S,A,R,V,E,J,left),p,b)) ->
    Diagram.Declared(S,A,R,arity,U,G,point,Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),p,Graph.compose(A(p),R(p),V,E,U,G,b,lc)):
  match signature:
    case Diagram.Signature{arities}:
      match dec:
        case (bv,member):
          (Bank.compose_at(A(p),R(p),V,E,U,G,arity(p),ls,point,b,lc,arities(p),bv,valid),
            left_member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc,p,b,member))

# A pair contains two independent certificates for one fixed leg description.
# This is equivalent to ordinary validity; no affine callback is duplicated.
# [impl->req~dpgraph-morphisms~1]
# [proof->req~dpgraph-pushout-data~1]
def inl(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -J: @p: S -> Data, -K: @p: S -> Data,
                +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>, +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
              +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +point: Graph.Shape<U,G>,
              signature: Diagram.Signature<S,A,R,arity>, valid: Graph.Valid(V,E,U,G,ls,point,lc) & Graph.Valid(V,E,U,G,ls,point,lc)) ->
    Diagram.Hom<S,A,R,arity,V,E,U,G,ls,point,Bank.Member(S,A,R,V,E,J,left),Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc)>:
  match valid:
    case (direct,preserved):
      Diagram.Hom{lc,direct,p => b => dec => left_preserves(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc,arity,ls,rs,point,signature,preserved,p,b,dec)}

# [proof->req~dpgraph-pushout-data~1]
# [proof->req~formula-translation~1]
def right_preserves(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -J: @p: S -> Data, -K: @p: S -> Data,
                +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>, +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
                      +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +point: Graph.Shape<U,G>,
                      signature: Diagram.Signature<S,A,R,arity>, valid: Graph.Valid(W,F,U,G,rs,point,rc),
                      +p: S, +b: Graph.Code<A(p),R(p),W,F>, dec: Diagram.Declared(S,A,R,arity,W,F,rs,Bank.Member(S,A,R,W,F,K,right),p,b)) ->
    Diagram.Declared(S,A,R,arity,U,G,point,Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),p,Graph.compose(A(p),R(p),W,F,U,G,b,rc)):
  match signature:
    case Diagram.Signature{arities}:
      match dec:
        case (bv,member):
          (Bank.compose_at(A(p),R(p),W,F,U,G,arity(p),rs,point,b,rc,arities(p),bv,valid),
            right_member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc,p,b,member))

# A pair contains two independent certificates for one fixed leg description.
# This is equivalent to ordinary validity; no affine callback is duplicated.
# [impl->req~dpgraph-morphisms~1]
# [proof->req~dpgraph-pushout-data~1]
def inr(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -J: @p: S -> Data, -K: @p: S -> Data,
                +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>, +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
              +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +point: Graph.Shape<U,G>,
              signature: Diagram.Signature<S,A,R,arity>, valid: Graph.Valid(W,F,U,G,rs,point,rc) & Graph.Valid(W,F,U,G,rs,point,rc)) ->
    Diagram.Hom<S,A,R,arity,W,F,U,G,rs,point,Bank.Member(S,A,R,W,F,K,right),Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc)>:
  match valid:
    case (direct,preserved):
      Diagram.Hom{rc,direct,p => b => dec => right_preserves(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc,arity,ls,rs,point,signature,preserved,p,b,dec)}

# The public union accepts certified banks and certified legs on the supplied
# point graph. No construction or universal property of that carrier is assumed.
# [impl->req~dpgraph-pushout-data~1]
def object(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
              -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -J: @p: S -> Data, -K: @p: S -> Data,
              +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +point: Graph.Shape<U,G>, endpoints: Graph.ShapeValid(U,G,point),
              lb: Bank.Certified<S,A,R,arity,V,E,J,ls>, rb: Bank.Certified<S,A,R,arity,W,F,K,rs>,
              l: Graph.CertifiedMap<V,E,U,G,ls,point>, r: Graph.CertifiedMap<W,F,U,G,rs,point>) -> Diagram.Object<S,A,R,U,G>:
  match lb rb l r:
    case Bank.Certified{left,lv} Bank.Certified{right,rv} Graph.Mapping{lc,lf} Graph.Mapping{rc,rf}:
      Diagram.Object{point,endpoints,Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),p => b => c => same => member => extensional(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc,p,b,c,same,member)}
