import Base
import ./Code.bend as Vocabulary
import ./Coherence.bend as Coherence
import ./Formula.bend as Formula
import ./Embed.bend as Embed
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/semantic/Graph.bend as Graph

# Transport along a mapped source equality commutes with the fixed projection.
def binding_cast(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -include: Builtin.Symbol -> S,
                 -V: Data, -E: Data, +code: Vocabulary.Code<S,A,R,include>, +p: Builtin.Symbol, +q: Builtin.Symbol,
                 +eq: {p == q : Builtin.Symbol}, +b: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E>) ->
    Graph.Same(A(include(q)),R(include(q)),V,E,
      Formula.cast(S,A,R,V,E,include(p),include(q),Equal.cong(Builtin.Symbol,S,include,p,q,eq),Embed.binding(S,A,R,include,V,E,code,p,b)),
      Embed.binding(S,A,R,include,V,E,code,q,Formula.cast(Builtin.Symbol,Arity.vertices,Arity.edges,V,E,p,q,eq,b))):
  %h@eq : Graph.Same(A(include(_)),R(include(_)),V,E,
      Formula.cast(S,A,R,V,E,include(p),include(_),Equal.cong(Builtin.Symbol,S,include,p,_,h),Embed.binding(S,A,R,include,V,E,code,p,b)),
      Embed.binding(S,A,R,include,V,E,code,_,Formula.cast(Builtin.Symbol,Arity.vertices,Arity.edges,V,E,p,_,h,b)))
  Graph.refl(A(include(p)),R(include(p)),V,E,Embed.binding(S,A,R,include,V,E,code,p,b))

# Equality reflection records the particular target path, so no uniqueness of
# equality proofs is assumed when changing the transport certificate.
def replace_path(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
                 -p: S, -q: S, +first: {p == q : S}, -second: {p == q : S}, eq: {first == second : {p == q : S}},
                 +b: Graph.Code<A(p),R(p),V,E>, +c: Graph.Code<A(q),R(q),V,E>) ->
    Graph.Same(A(q),R(q),V,E,Formula.cast(S,A,R,V,E,p,q,second,b),c) ->
    Graph.Same(A(q),R(q),V,E,Formula.cast(S,A,R,V,E,p,q,first,b),c):
  %eq : Graph.Same(A(q),R(q),V,E,Formula.cast(S,A,R,V,E,p,q,_,b),c) ->
    Graph.Same(A(q),R(q),V,E,Formula.cast(S,A,R,V,E,p,q,first,b),c)
  same => same

def cancel_at(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
              -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
              -V: Data, -E: Data, +code: Vocabulary.Code<S,A,R,include>, +p: Builtin.Symbol, +q: Builtin.Symbol,
              +b: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E>, +c: Graph.Code<Arity.vertices(q),Arity.edges(q),V,E>,
              +pq: {p == q : Builtin.Symbol}, +target: {include(p) == include(q) : S},
              coherent: {Equal.cong(Builtin.Symbol,S,include,p,q,pq) == target : {include(p) == include(q) : S}},
              at: Vocabulary.At<S,A,R,arity,include,code,q>,
              same: Graph.Same(A(include(q)),R(include(q)),V,E,
                Formula.cast(S,A,R,V,E,include(p),include(q),target,Embed.binding(S,A,R,include,V,E,code,p,b)),
                Embed.binding(S,A,R,include,V,E,code,q,c))) ->
    Graph.Same(Arity.vertices(q),Arity.edges(q),V,E,Formula.cast(Builtin.Symbol,Arity.vertices,Arity.edges,V,E,p,q,pq,b),c):
  Embed.injective_at(S,A,R,arity,include,V,E,code,q,
    Formula.cast(Builtin.Symbol,Arity.vertices,Arity.edges,V,E,p,q,pq,b),c,at,
    Graph.trans(A(include(q)),R(include(q)),V,E,
      Embed.binding(S,A,R,include,V,E,code,q,Formula.cast(Builtin.Symbol,Arity.vertices,Arity.edges,V,E,p,q,pq,b)),
      Formula.cast(S,A,R,V,E,include(p),include(q),Equal.cong(Builtin.Symbol,S,include,p,q,pq),Embed.binding(S,A,R,include,V,E,code,p,b)),
      Embed.binding(S,A,R,include,V,E,code,q,c),
      Graph.sym(A(include(q)),R(include(q)),V,E,
        Formula.cast(S,A,R,V,E,include(p),include(q),Equal.cong(Builtin.Symbol,S,include,p,q,pq),Embed.binding(S,A,R,include,V,E,code,p,b)),
        Embed.binding(S,A,R,include,V,E,code,q,Formula.cast(Builtin.Symbol,Arity.vertices,Arity.edges,V,E,p,q,pq,b)),
        binding_cast(S,A,R,include,V,E,code,p,q,pq,b)),
      replace_path(S,A,R,V,E,include(p),include(q),Equal.cong(Builtin.Symbol,S,include,p,q,pq),target,coherent,
        Embed.binding(S,A,R,include,V,E,code,p,b),Embed.binding(S,A,R,include,V,E,code,q,c),same)))

def reflected(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
              -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
              -V: Data, -E: Data, +code: Vocabulary.Code<S,A,R,include>, +p: Builtin.Symbol, +q: Builtin.Symbol,
              +b: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E>, +c: Graph.Code<Arity.vertices(q),Arity.edges(q),V,E>,
              +target: {include(p) == include(q) : S},
              result: (&pq: {p == q : Builtin.Symbol} ->
                {Equal.cong(Builtin.Symbol,S,include,p,q,pq) == target : {include(p) == include(q) : S}}),
              at: Vocabulary.At<S,A,R,arity,include,code,q>,
              same: Graph.Same(A(include(q)),R(include(q)),V,E,
                Formula.cast(S,A,R,V,E,include(p),include(q),target,Embed.binding(S,A,R,include,V,E,code,p,b)),
                Embed.binding(S,A,R,include,V,E,code,q,c))) ->
    Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,V,E,Formula.Formula{p,b},Formula.Formula{q,c}):
  match result:
    case (pq,coherent):
      +pq: {p == q : Builtin.Symbol} = pq
      (pq,cancel_at(S,A,R,arity,include,V,E,code,p,q,b,c,pq,target,coherent,at,same))

# The complete formula comparison preserves symbol identity and both actions.
# [proof->req~formalcd-signature-extension~1]
def formulas(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
             -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
             -V: Data, -E: Data, +code: Vocabulary.Code<S,A,R,include>, +p: Builtin.Symbol, +q: Builtin.Symbol,
             +b: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E>, +c: Graph.Code<Arity.vertices(q),Arity.edges(q),V,E>,
             injective: Coherence.Reflect(Builtin.Symbol,S,include), at: Vocabulary.At<S,A,R,arity,include,code,q>,
             same: Formula.Same(S,A,R,V,E,Formula.Formula{include(p),Embed.binding(S,A,R,include,V,E,code,p,b)},
               Formula.Formula{include(q),Embed.binding(S,A,R,include,V,E,code,q,c)})) ->
    Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,V,E,Formula.Formula{p,b},Formula.Formula{q,c}):
  match same:
    case (target,binding):
      +target: {include(p) == include(q) : S} = target
      reflected(S,A,R,arity,include,V,E,code,p,q,b,c,target,injective(p,q,target),at,binding)
