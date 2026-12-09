import Base
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ../semantic/Semantics.bend as Semantics
import ../restriction/Model.bend as Model
import ../pushout/Bank.bend as Bank

# Exact declaration images are indexed translated banks. The index is retained
# even when original formulas repeat or different formulas have the same image.
# [proof->req~dpgraph-declaration-image~1]
def image_member(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                 -V: Data, -E: Data, -W: Data, -F: Data, -J: @p: S -> Data,
                 +bank: Bank.Code<S,A,R,V,E,J>, +map: Graph.Code<V,E,W,F>,
                 +p: S, +b: Graph.Code<A(p),R(p),V,E>, member: Bank.Member(S,A,R,V,E,J,bank,p,b)) ->
    Bank.Member(S,A,R,W,F,J,Bank.translate(S,A,R,V,E,W,F,J,bank,map),p,Graph.compose(A(p),R(p),V,E,W,F,b,map)):
  match member:
    case (+i,same):
      (i,Graph.trans(A(p),R(p),W,F,
        Bank.binding(S,A,R,W,F,J,Bank.translate(S,A,R,V,E,W,F,J,bank,map),p,i),
        Graph.compose(A(p),R(p),V,E,W,F,Bank.binding(S,A,R,V,E,J,bank,p,i),map),
        Graph.compose(A(p),R(p),V,E,W,F,b,map),
        Bank.translate_binding(S,A,R,V,E,W,F,J,bank,map,p,i),Graph.post_cong(A(p),R(p),V,E,W,F,Bank.binding(S,A,R,V,E,J,bank,p,i),b,map,same)))

def preserves(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
              -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, -W: Data, -F: Data, -J: @p: S -> Data,
              +source: Graph.Shape<V,E>, +target: Graph.Shape<W,F>, +bank: Bank.Code<S,A,R,V,E,J>, +map: Graph.Code<V,E,W,F>,
              signature: Diagram.Signature<S,A,R,arity>, valid: Graph.Valid(V,E,W,F,source,target,map),
              +p: S, +b: Graph.Code<A(p),R(p),V,E>, dec: Diagram.Declared(S,A,R,arity,V,E,source,Bank.Member(S,A,R,V,E,J,bank),p,b)) ->
    Diagram.Declared(S,A,R,arity,W,F,target,Bank.Member(S,A,R,W,F,J,Bank.translate(S,A,R,V,E,W,F,J,bank,map)),p,Graph.compose(A(p),R(p),V,E,W,F,b,map)):
  match signature:
    case Diagram.Signature{arities}:
      match dec:
        case (bv,member):
          (Bank.compose_at(A(p),R(p),V,E,W,F,arity(p),source,target,b,map,arities(p),bv,valid),
           image_member(S,A,R,V,E,W,F,J,bank,map,p,b,member))

# The same map is certified twice for independent affine consumers.
# [impl->req~dpgraph-morphisms~1]
# [proof->req~dpgraph-declaration-image~1]
def hom(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
        -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, -W: Data, -F: Data, -J: @p: S -> Data,
        +source: Graph.Shape<V,E>, +target: Graph.Shape<W,F>, +bank: Bank.Code<S,A,R,V,E,J>, +map: Graph.Code<V,E,W,F>,
        signature: Diagram.Signature<S,A,R,arity>, valid: Graph.Valid(V,E,W,F,source,target,map),
        preservation_valid: Graph.Valid(V,E,W,F,source,target,map)) ->
    Diagram.Hom<S,A,R,arity,V,E,W,F,source,target,Bank.Member(S,A,R,V,E,J,bank),Bank.Member(S,A,R,W,F,J,Bank.translate(S,A,R,V,E,W,F,J,bank,map))>:
  Diagram.Hom{map,valid,p => b => dec => preserves(S,A,R,arity,V,E,W,F,J,source,target,bank,map,signature,preservation_valid,p,b,dec)}

def reflect_at(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
               -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -J: @p: S -> Data,
               -source: Graph.Shape<V,E>,
               -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
               +bank: Bank.Code<S,A,R,V,E,J>, +map: Graph.Code<V,E,W,F>, +model: Graph.Code<W,F,U,G>,
               ext: Diagram.Extensional(S,A,R,U,G,meaning), bank_valid: Bank.Valid(S,A,R,arity,V,E,J,source,bank),
               holds: Model.IsModel(S,A,R,arity,V,E,U,G,source,Bank.Member(S,A,R,V,E,J,bank),meaning,Graph.compose(V,E,W,F,U,G,map,model)),
               +p: S, +b: Graph.Code<A(p),R(p),W,F>, +i: J(p),
               same: Graph.Same(A(p),R(p),W,F,Bank.binding(S,A,R,W,F,J,Bank.translate(S,A,R,V,E,W,F,J,bank,map),p,i),b)) ->
    Semantics.CodeSatisfies(S,A,R,W,F,U,G,meaning,p,b,model):
  match bank map:
    case Bank.Code{v,e} Graph.Code{Fn.Code{mv},Fn.Code{me}}:
      ext(p,
        Graph.compose(A(p),R(p),W,F,U,G,Bank.binding(S,A,R,W,F,J,Bank.translate(S,A,R,V,E,W,F,J,bank,map),p,i),model),
        Graph.compose(A(p),R(p),W,F,U,G,b,model),
        Graph.post_cong(A(p),R(p),W,F,U,G,Bank.binding(S,A,R,W,F,J,Bank.translate(S,A,R,V,E,W,F,J,bank,map),p,i),b,model,same),
        Semantics.translate_backward(S,A,R,V,E,W,F,U,G,meaning,p,Bank.binding(S,A,R,V,E,J,bank,p,i),map,model,
          holds(p,Bank.binding(S,A,R,V,E,J,bank,p,i),Bank.declared(S,A,R,arity,V,E,J,source,bank,bank_valid,p,i))))

def reflect_declared(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                     -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -J: @p: S -> Data,
                     -source: Graph.Shape<V,E>, -target: Graph.Shape<W,F>,
                     -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
                     +bank: Bank.Code<S,A,R,V,E,J>, +map: Graph.Code<V,E,W,F>, +model: Graph.Code<W,F,U,G>,
                     ext: Diagram.Extensional(S,A,R,U,G,meaning), bank_valid: Bank.Valid(S,A,R,arity,V,E,J,source,bank),
                     holds: Model.IsModel(S,A,R,arity,V,E,U,G,source,Bank.Member(S,A,R,V,E,J,bank),meaning,Graph.compose(V,E,W,F,U,G,map,model)),
                     +p: S, +b: Graph.Code<A(p),R(p),W,F>,
                     dec: Diagram.Declared(S,A,R,arity,W,F,target,Bank.Member(S,A,R,W,F,J,Bank.translate(S,A,R,V,E,W,F,J,bank,map)),p,b)) ->
    Semantics.CodeSatisfies(S,A,R,W,F,U,G,meaning,p,b,model):
  match dec:
    case (valid,(i,same)):
      reflect_at(S,A,R,arity,V,E,W,F,U,G,J,source,meaning,bank,map,model,ext,bank_valid,holds,p,b,i,same)

# The converse requires the exact image predicate. No extra target obligation is
# discarded, and the interpretation needs only full-map equality extensionality.
# [proof->req~dpgraph-declaration-image~1]
def reflect_holds(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                  -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -J: @p: S -> Data,
                  -source: Graph.Shape<V,E>, -target: Graph.Shape<W,F>,
                  -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
                  +bank: Bank.Code<S,A,R,V,E,J>, +map: Graph.Code<V,E,W,F>, +model: Graph.Code<W,F,U,G>,
                  ext: Diagram.Extensional(S,A,R,U,G,meaning), bank_valid: Bank.Valid(S,A,R,arity,V,E,J,source,bank),
                  holds: Model.IsModel(S,A,R,arity,V,E,U,G,source,Bank.Member(S,A,R,V,E,J,bank),meaning,Graph.compose(V,E,W,F,U,G,map,model))) ->
    Model.IsModel(S,A,R,arity,W,F,U,G,target,Bank.Member(S,A,R,W,F,J,Bank.translate(S,A,R,V,E,W,F,J,bank,map)),meaning,model):
  p => b => dec => reflect_declared(S,A,R,arity,V,E,W,F,U,G,J,source,target,meaning,bank,map,model,ext,bank_valid,holds,p,b,dec)

# [proof->req~dpgraph-declaration-image~1]
def reflect_model(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                  -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -J: @p: S -> Data,
                  -source: Graph.Shape<V,E>, -target: Graph.Shape<W,F>, -omega: Graph.Shape<U,G>,
                  -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
                  +bank: Bank.Code<S,A,R,V,E,J>, +map: Graph.Code<V,E,W,F>, +model: Graph.Code<W,F,U,G>,
                  valid: Graph.Valid(W,F,U,G,target,omega,model), ext: Diagram.Extensional(S,A,R,U,G,meaning),
                  bank_valid: Bank.Valid(S,A,R,arity,V,E,J,source,bank),
                  holds: Model.IsModel(S,A,R,arity,V,E,U,G,source,Bank.Member(S,A,R,V,E,J,bank),meaning,Graph.compose(V,E,W,F,U,G,map,model))) ->
    Model.Model<S,A,R,arity,W,F,U,G,target,omega,Bank.Member(S,A,R,W,F,J,Bank.translate(S,A,R,V,E,W,F,J,bank,map)),meaning>:
  Model.Model{model,valid,reflect_holds(S,A,R,arity,V,E,W,F,U,G,J,source,target,meaning,bank,map,model,ext,bank_valid,holds)}
