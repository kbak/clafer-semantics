import Base
import ./Graph.bend as Graph
import ./Function.bend as Fn
import ./Diagram.bend as Diagram

# SoSyM Appendix 2, meanings and satisfaction preceding Theorem 3 (legacy B.5).
# Extensionality here is respect for represented equality, not closure under
# graph isomorphism or inference. The predicate itself remains arbitrary.
# [impl->req~dpgraph-interpretation~1]
type Interpretation<-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -U: Data, -G: Data> is Type:
  Interpretation{shape: Graph.Shape<U,G>, endpoints: Graph.ShapeValid(U,G,shape),
                 -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
                 respects: Diagram.Extensional(S,A,R,U,G,meaning)}

def CodeSatisfies(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
              -V: Data, -E: Data, -U: Data, -G: Data,
              meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
              +p: S, b: Graph.Code<A(p),R(p),V,E>, m: Graph.Code<V,E,U,G>) -> Type:
  meaning(p,Graph.compose(A(p),R(p),V,E,U,G,b,m))

# [proof->req~dpgraph-interpretation~1]
def respects(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
             -V: Data, -E: Data, -U: Data, -G: Data,
             -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
             ext: Diagram.Extensional(S,A,R,U,G,meaning),
             +p: S, +b: Graph.Code<A(p),R(p),V,E>, +b2: Graph.Code<A(p),R(p),V,E>,
             +m: Graph.Code<V,E,U,G>, +m2: Graph.Code<V,E,U,G>,
             rb: Graph.Realizes(A(p),R(p),V,E,b),
             eb: Graph.Same(A(p),R(p),V,E,b,b2), em: Graph.Same(V,E,U,G,m,m2),
             sat: CodeSatisfies(S,A,R,V,E,U,G,meaning,p,b,m)) -> CodeSatisfies(S,A,R,V,E,U,G,meaning,p,b2,m2):
  ext(p,Graph.compose(A(p),R(p),V,E,U,G,b,m),Graph.compose(A(p),R(p),V,E,U,G,b2,m2),
      Graph.compose_cong(A(p),R(p),V,E,U,G,b,b2,m,m2,rb,eb,em),sat)

# Composition is the full-binding translation. These two directions are
# independent of the predicate and hold even before using its respect proof.
def translate_forward(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                      -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data,
                      -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
                      +p: S, +b: Graph.Code<A(p),R(p),V,E>, +f: Graph.Code<V,E,W,F>, +m: Graph.Code<W,F,U,G>,
                      sat: CodeSatisfies(S,A,R,W,F,U,G,meaning,p,Graph.compose(A(p),R(p),V,E,W,F,b,f),m)) ->
    CodeSatisfies(S,A,R,V,E,U,G,meaning,p,b,Graph.compose(V,E,W,F,U,G,f,m)):
  match b f m:
    case Graph.Code{Fn.Code{bv},Fn.Code{be}} Graph.Code{Fn.Code{fv},Fn.Code{fe}} Graph.Code{Fn.Code{mv},Fn.Code{me}}:
      sat

def translate_backward(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                       -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data,
                       -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
                       +p: S, +b: Graph.Code<A(p),R(p),V,E>, +f: Graph.Code<V,E,W,F>, +m: Graph.Code<W,F,U,G>,
                       sat: CodeSatisfies(S,A,R,V,E,U,G,meaning,p,b,Graph.compose(V,E,W,F,U,G,f,m))) ->
    CodeSatisfies(S,A,R,W,F,U,G,meaning,p,Graph.compose(A(p),R(p),V,E,W,F,b,f),m):
  match b f m:
    case Graph.Code{Fn.Code{bv},Fn.Code{be}} Graph.Code{Fn.Code{fv},Fn.Code{fe}} Graph.Code{Fn.Code{mv},Fn.Code{me}}:
      sat

# The converse consumes its own witnesses, as do separate implications in the
# existing satisfaction-translation API.
def respects_backward(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                      -V: Data, -E: Data, -U: Data, -G: Data,
                      -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
                      ext: Diagram.Extensional(S,A,R,U,G,meaning),
                      +p: S, +b: Graph.Code<A(p),R(p),V,E>, +b2: Graph.Code<A(p),R(p),V,E>,
                      +m: Graph.Code<V,E,U,G>, +m2: Graph.Code<V,E,U,G>,
                      rb2: Graph.Realizes(A(p),R(p),V,E,b2),
                      eb: Graph.Same(A(p),R(p),V,E,b,b2), em: Graph.Same(V,E,U,G,m,m2),
                      sat: CodeSatisfies(S,A,R,V,E,U,G,meaning,p,b2,m2)) -> CodeSatisfies(S,A,R,V,E,U,G,meaning,p,b,m):
  respects(S,A,R,V,E,U,G,meaning,ext,p,b2,b,m2,m,rb2,
           Graph.sym(A(p),R(p),V,E,b,b2,eb),Graph.sym(V,E,U,G,m,m2,em),sat)

# [impl->req~dpgraph-interpretation~1]
def Satisfies(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
              -arity: @p: S -> Graph.Shape<A(p),R(p)>,
              -V: Data, -E: Data, -U: Data, -G: Data,
              -source: Graph.Shape<V,E>, -omega: Graph.Shape<U,G>,
              meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
              +p: S, b: Graph.CertifiedMap<A(p),R(p),V,E,arity(p),source>,
              m: Graph.CertifiedMap<V,E,U,G,source,omega>) -> Type:
  match b m:
    case Graph.Mapping{bc,bv} Graph.Mapping{mc,mv}:
      CodeSatisfies(S,A,R,V,E,U,G,meaning,p,bc,mc)

def certified_respects(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                       -arity: @p: S -> Graph.Shape<A(p),R(p)>,
                       -V: Data, -E: Data, -U: Data, -G: Data,
                       -source: Graph.Shape<V,E>, -omega: Graph.Shape<U,G>,
                       -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
                       ext: Diagram.Extensional(S,A,R,U,G,meaning), +p: S,
                       b: Graph.CertifiedMap<A(p),R(p),V,E,arity(p),source>,
                       b2: Graph.CertifiedMap<A(p),R(p),V,E,arity(p),source>,
                       m: Graph.CertifiedMap<V,E,U,G,source,omega>,
                       m2: Graph.CertifiedMap<V,E,U,G,source,omega>,
                       eb: Graph.EqualMap(A(p),R(p),V,E,arity(p),source,b,b2),
                       em: Graph.EqualMap(V,E,U,G,source,omega,m,m2),
                       sat: Satisfies(S,A,R,arity,V,E,U,G,source,omega,meaning,p,b,m)) ->
    Satisfies(S,A,R,arity,V,E,U,G,source,omega,meaning,p,b2,m2):
  match b b2 m m2:
    case Graph.Mapping{bc,bv} Graph.Mapping{b2c,b2v} Graph.Mapping{mc,mv} Graph.Mapping{m2c,m2v}:
      respects(S,A,R,V,E,U,G,meaning,ext,p,bc,b2c,mc,m2c,Graph.realizes(A(p),R(p),V,E,arity(p),source,bc,bv),eb,em,sat)

def certified_translate_forward(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                                -arity: @p: S -> Graph.Shape<A(p),R(p)>,
                                -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data,
                                -source: Graph.Shape<V,E>, -target: Graph.Shape<W,F>, -omega: Graph.Shape<U,G>,
                                -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
                                +p: S, b: Graph.CertifiedMap<A(p),R(p),V,E,arity(p),source>,
                                f: Graph.CertifiedMap<V,E,W,F,source,target>,
                                m: Graph.CertifiedMap<W,F,U,G,target,omega>,
                                sat: Satisfies(S,A,R,arity,W,F,U,G,target,omega,meaning,p,
                                  Graph.compose_mapping(A(p),R(p),V,E,W,F,arity(p),source,target,b,f),m)) ->
    Satisfies(S,A,R,arity,V,E,U,G,source,omega,meaning,p,b,Graph.compose_mapping(V,E,W,F,U,G,source,target,omega,f,m)):
  match b f m:
    case Graph.Mapping{bc,bv} Graph.Mapping{fc,fv} Graph.Mapping{mc,mv}:
      translate_forward(S,A,R,V,E,W,F,U,G,meaning,p,bc,fc,mc,sat)

def certified_translate_backward(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                                 -arity: @p: S -> Graph.Shape<A(p),R(p)>,
                                 -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data,
                                 -source: Graph.Shape<V,E>, -target: Graph.Shape<W,F>, -omega: Graph.Shape<U,G>,
                                 -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
                                 +p: S, b: Graph.CertifiedMap<A(p),R(p),V,E,arity(p),source>,
                                 f: Graph.CertifiedMap<V,E,W,F,source,target>,
                                 m: Graph.CertifiedMap<W,F,U,G,target,omega>,
                                 sat: Satisfies(S,A,R,arity,V,E,U,G,source,omega,meaning,p,b,
                                   Graph.compose_mapping(V,E,W,F,U,G,source,target,omega,f,m))) ->
    Satisfies(S,A,R,arity,W,F,U,G,target,omega,meaning,p,Graph.compose_mapping(A(p),R(p),V,E,W,F,arity(p),source,target,b,f),m):
  match b f m:
    case Graph.Mapping{bc,bv} Graph.Mapping{fc,fv} Graph.Mapping{mc,mv}:
      translate_backward(S,A,R,V,E,W,F,U,G,meaning,p,bc,fc,mc,sat)

def certified_respects_backward(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                                -arity: @p: S -> Graph.Shape<A(p),R(p)>,
                                -V: Data, -E: Data, -U: Data, -G: Data,
                                -source: Graph.Shape<V,E>, -omega: Graph.Shape<U,G>,
                                -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
                                ext: Diagram.Extensional(S,A,R,U,G,meaning), +p: S,
                                b: Graph.CertifiedMap<A(p),R(p),V,E,arity(p),source>,
                                b2: Graph.CertifiedMap<A(p),R(p),V,E,arity(p),source>,
                                m: Graph.CertifiedMap<V,E,U,G,source,omega>,
                                m2: Graph.CertifiedMap<V,E,U,G,source,omega>,
                                eb: Graph.EqualMap(A(p),R(p),V,E,arity(p),source,b,b2),
                                em: Graph.EqualMap(V,E,U,G,source,omega,m,m2),
                                sat: Satisfies(S,A,R,arity,V,E,U,G,source,omega,meaning,p,b2,m2)) ->
    Satisfies(S,A,R,arity,V,E,U,G,source,omega,meaning,p,b,m):
  match b b2 m m2:
    case Graph.Mapping{bc,bv} Graph.Mapping{b2c,b2v} Graph.Mapping{mc,mv} Graph.Mapping{m2c,m2v}:
      respects_backward(S,A,R,V,E,U,G,meaning,ext,p,bc,b2c,mc,m2c,Graph.realizes(A(p),R(p),V,E,arity(p),source,b2c,b2v),eb,em,sat)
