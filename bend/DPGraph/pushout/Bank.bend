import Base
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram

# SoSyM B.4 Definitions 8–9: an arbitrary indexed bank of full bindings.
# Indices need not be finite, enumerable, or unique for a declaration.
# [impl->req~dpgraph-pushout-data~1]
type Code<-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
          -V: Data, -E: Data, -J: @p: S -> Data> is Data:
  Code{-vertices: @p: S -> J(p) -> A(p) -> V,
       -edges: @p: S -> J(p) -> R(p) -> E}

def binding(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
              -V: Data, -E: Data, -J: @p: S -> Data, bank: Code<S,A,R,V,E,J>, -p: S, -i: J(p)) -> Graph.Code<A(p),R(p),V,E>:
  match bank:
    case Code{v,e}:
      Graph.Code{Fn.Code{x => v(p,i,x)},Fn.Code{x => e(p,i,x)}}

# Independent live validity queries certify every canonical full binding.
def Valid(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
            -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, -J: @p: S -> Data,
            -shape: Graph.Shape<V,E>, +bank: Code<S,A,R,V,E,J>) -> Type:
  @+p: S -> @+i: J(p) -> Graph.Valid(A(p),R(p),V,E,arity(p),shape,binding(S,A,R,V,E,J,bank,p,i))

type Certified<-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
               -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, -J: @p: S -> Data, -shape: Graph.Shape<V,E>> is Type:
  Certified{+code: Code<S,A,R,V,E,J>, valid: Valid(S,A,R,arity,V,E,J,shape,code)}

# A member retains its index and equality of both complete binding actions.
def Member(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
             -V: Data, -E: Data, -J: @p: S -> Data, +bank: Code<S,A,R,V,E,J>, p: S, b: Graph.Code<A(p),R(p),V,E>) -> Type:
  &i: J(p) -> Graph.Same(A(p),R(p),V,E,binding(S,A,R,V,E,J,bank,p,i),b)

def extend_at(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                -V: Data, -E: Data, -J: @p: S -> Data, +bank: Code<S,A,R,V,E,J>, +p: S,
                +b: Graph.Code<A(p),R(p),V,E>, +c: Graph.Code<A(p),R(p),V,E>, +i: J(p),
                original: Graph.Same(A(p),R(p),V,E,binding(S,A,R,V,E,J,bank,p,i),b), same: Graph.Same(A(p),R(p),V,E,b,c)) -> Member(S,A,R,V,E,J,bank,p,c):
  (i,Graph.trans(A(p),R(p),V,E,binding(S,A,R,V,E,J,bank,p,i),b,c,original,same))

# [proof->req~dpgraph-pushout-data~1]
def extensional(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                  -V: Data, -E: Data, -J: @p: S -> Data, +bank: Code<S,A,R,V,E,J>, +p: S,
                  +b: Graph.Code<A(p),R(p),V,E>, +c: Graph.Code<A(p),R(p),V,E>, same: Graph.Same(A(p),R(p),V,E,b,c), member: Member(S,A,R,V,E,J,bank,p,b)) -> Member(S,A,R,V,E,J,bank,p,c):
  match member:
    case (i,original):
      extend_at(S,A,R,V,E,J,bank,p,b,c,i,original,same)

# [proof->req~dpgraph-pushout-data~1]
def declared(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
               -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, -J: @p: S -> Data,
               -shape: Graph.Shape<V,E>, +bank: Code<S,A,R,V,E,J>, valid: Valid(S,A,R,arity,V,E,J,shape,bank), +p: S, +i: J(p)) ->
    Diagram.Declared(S,A,R,arity,V,E,shape,Member(S,A,R,V,E,J,bank),p,binding(S,A,R,V,E,J,bank,p,i)):
  (valid(p,i),(i,Graph.refl(A(p),R(p),V,E,binding(S,A,R,V,E,J,bank,p,i))))

# Certification is required at the public construction boundary.
# [impl->req~dpgraph-pushout-data~1]
def object(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
             -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, -J: @p: S -> Data,
             +shape: Graph.Shape<V,E>, endpoints: Graph.ShapeValid(V,E,shape), bank: Certified<S,A,R,arity,V,E,J,shape>) -> Diagram.Object<S,A,R,V,E>:
  match bank:
    case Certified{code,valid}:
      Diagram.Object{shape,endpoints,Member(S,A,R,V,E,J,code),p => b => c => same => member => extensional(S,A,R,V,E,J,code,p,b,c,same,member)}

# Formula translation acts on every vertex and edge, keeping the symbol/index.
# [impl->req~formula-translation~1]
def translate(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                -V: Data, -E: Data, -W: Data, -F: Data, -J: @p: S -> Data,
                bank: Code<S,A,R,V,E,J>, map: Graph.Code<V,E,W,F>) -> Code<S,A,R,W,F,J>:
  match bank map:
    case Code{v,e} Graph.Code{Fn.Code{fv},Fn.Code{fe}}:
      Code{p => i => x => fv(v(p,i,x)),p => i => x => fe(e(p,i,x))}

# [proof->req~formula-translation~1]
def translate_binding(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                        -V: Data, -E: Data, -W: Data, -F: Data, -J: @p: S -> Data,
                        +bank: Code<S,A,R,V,E,J>, +map: Graph.Code<V,E,W,F>, +p: S, +i: J(p)) ->
    Graph.Same(A(p),R(p),W,F,binding(S,A,R,W,F,J,translate(S,A,R,V,E,W,F,J,bank,map),p,i),Graph.compose(A(p),R(p),V,E,W,F,binding(S,A,R,V,E,J,bank,p,i),map)):
  match bank map:
    case Code{v,e} Graph.Code{Fn.Code{fv},Fn.Code{fe}}:
      (x => {==},x => {==})

# Moving a binding-validity certificate between equal arity descriptors.
def source_valid(-X: Data, -Y: Data, -V: Data, -E: Data,
                    -expected: Graph.Shape<X,Y>, +actual: Graph.Shape<X,Y>, +eq: {actual == expected : Graph.Shape<X,Y>},
                    -target: Graph.Shape<V,E>, +b: Graph.Code<X,Y,V,E>, valid: Graph.Valid(X,Y,V,E,expected,target,b)) -> Graph.Valid(X,Y,V,E,actual,target,b):
  %Equal.sym(Graph.Shape<X,Y>,actual,expected,eq) : Graph.Valid(X,Y,V,E,_,target,b)
  valid

def compose_at(-X: Data, -Y: Data, -V: Data, -E: Data, -W: Data, -F: Data,
                  -expected: Graph.Shape<X,Y>, +source: Graph.Shape<V,E>, +target: Graph.Shape<W,F>,
                  +b: Graph.Code<X,Y,V,E>, +map: Graph.Code<V,E,W,F>,
                  actual: &shape: Graph.Shape<X,Y> -> ({shape == expected : Graph.Shape<X,Y>} & Graph.ShapeValid(X,Y,shape)),
                  bv: Graph.Valid(X,Y,V,E,expected,source,b), mv: Graph.Valid(V,E,W,F,source,target,map)) -> Graph.Valid(X,Y,W,F,expected,target,Graph.compose(X,Y,V,E,W,F,b,map)):
  match actual:
    case (+shape,(+eq,endpoints)):
      %eq : Graph.Valid(X,Y,W,F,_,target,Graph.compose(X,Y,V,E,W,F,b,map))
      Graph.valid_compose(X,Y,V,E,W,F,shape,source,target,b,map,source_valid(X,Y,V,E,expected,shape,eq,source,b,bv),mv)

# [proof->req~formula-translation~1]
def translate_valid(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                      -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, -W: Data, -F: Data, -J: @p: S -> Data,
                      +source: Graph.Shape<V,E>, +target: Graph.Shape<W,F>, +bank: Code<S,A,R,V,E,J>, +map: Graph.Code<V,E,W,F>,
                      signature: Diagram.Signature<S,A,R,arity>, bank_valid: Valid(S,A,R,arity,V,E,J,source,bank), map_valid: Graph.Valid(V,E,W,F,source,target,map)) ->
    Valid(S,A,R,arity,W,F,J,target,translate(S,A,R,V,E,W,F,J,bank,map)):
  match bank map signature:
    case Code{v,e} Graph.Code{Fn.Code{fv},Fn.Code{fe}} Diagram.Signature{arities}:
      p => i => compose_at(A(p),R(p),V,E,W,F,arity(p),source,target,binding(S,A,R,V,E,J,bank,p,i),map,arities(p),bank_valid(p,i),map_valid)
