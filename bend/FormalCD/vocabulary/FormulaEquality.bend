import Base
import ./Code.bend as Vocabulary
import ./Formula.bend as Formula
import ./Embed.bend as Embed
import ./Injective.bend as Injective
import ./Coherence.bend as Coherence
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/semantic/Graph.bend as Graph

def sym_path(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
             -p: S, -q: S, +e: {p == q : S}, +b: Graph.Code<A(p),R(p),V,E>) ->
    @+c: Graph.Code<A(q),R(q),V,E> -> Graph.Same(A(q),R(q),V,E,Formula.cast(S,A,R,V,E,p,q,e,b),c) ->
      Formula.Same(S,A,R,V,E,Formula.Formula{q,c},Formula.Formula{p,b}):
  %h@e : @+c: Graph.Code<A(_),R(_),V,E> -> Graph.Same(A(_),R(_),V,E,Formula.cast(S,A,R,V,E,p,_,h,b),c) ->
      Formula.Same(S,A,R,V,E,Formula.Formula{_,c},Formula.Formula{p,b})
  c => same => ({==},Graph.sym(A(p),R(p),V,E,b,c,same))

# Symmetry reverses the supplied symbol path without assuming path uniqueness.
# [proof->req~formalcd-signature-extension~1]
def sym(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
        +f: Formula.Code<S,A,R,V,E>, +g: Formula.Code<S,A,R,V,E>,
        same: Formula.Same(S,A,R,V,E,f,g)) -> Formula.Same(S,A,R,V,E,g,f):
  match f g:
    case Formula.Formula{p,b} Formula.Formula{q,c}:
      match same:
        case (e,maps): sym_path(S,A,R,V,E,p,q,e,b,c,maps)

def cast_cong(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
              -p: S, -q: S, +e: {p == q : S}, +b: Graph.Code<A(p),R(p),V,E>, +c: Graph.Code<A(p),R(p),V,E>) ->
    Graph.Same(A(p),R(p),V,E,b,c) ->
      Graph.Same(A(q),R(q),V,E,Formula.cast(S,A,R,V,E,p,q,e,b),Formula.cast(S,A,R,V,E,p,q,e,c)):
  %h@e : Graph.Same(A(p),R(p),V,E,b,c) ->
      Graph.Same(A(_),R(_),V,E,Formula.cast(S,A,R,V,E,p,_,h,b),Formula.cast(S,A,R,V,E,p,_,h,c))
  same => same

def trans_second(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
                 -p: S, -r: S, +b: Graph.Code<A(p),R(p),V,E>, +c: Graph.Code<A(p),R(p),V,E>, +d: Graph.Code<A(r),R(r),V,E>,
                 first: Graph.Same(A(p),R(p),V,E,b,c),
                 second: Formula.Same(S,A,R,V,E,Formula.Formula{p,c},Formula.Formula{r,d})) ->
    Formula.Same(S,A,R,V,E,Formula.Formula{p,b},Formula.Formula{r,d}):
  match second:
    case (e,maps):
      +e: {p == r : S} = e
      (e,Graph.trans(A(r),R(r),V,E,Formula.cast(S,A,R,V,E,p,r,e,b),Formula.cast(S,A,R,V,E,p,r,e,c),d,
        cast_cong(S,A,R,V,E,p,r,e,b,c,first),maps))

def trans_path(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
               -p: S, -q: S, -r: S, +e: {p == q : S}, +b: Graph.Code<A(p),R(p),V,E>, +d: Graph.Code<A(r),R(r),V,E>) ->
    @+c: Graph.Code<A(q),R(q),V,E> -> Graph.Same(A(q),R(q),V,E,Formula.cast(S,A,R,V,E,p,q,e,b),c) ->
      Formula.Same(S,A,R,V,E,Formula.Formula{q,c},Formula.Formula{r,d}) ->
      Formula.Same(S,A,R,V,E,Formula.Formula{p,b},Formula.Formula{r,d}):
  %h@e : @+c: Graph.Code<A(_),R(_),V,E> -> Graph.Same(A(_),R(_),V,E,Formula.cast(S,A,R,V,E,p,_,h,b),c) ->
      Formula.Same(S,A,R,V,E,Formula.Formula{_,c},Formula.Formula{r,d}) ->
      Formula.Same(S,A,R,V,E,Formula.Formula{p,b},Formula.Formula{r,d})
  c => first => second => trans_second(S,A,R,V,E,p,r,b,c,d,first,second)

# [proof->req~formalcd-signature-extension~1]
def trans(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
          +f: Formula.Code<S,A,R,V,E>, +g: Formula.Code<S,A,R,V,E>, +h: Formula.Code<S,A,R,V,E>,
          first: Formula.Same(S,A,R,V,E,f,g), second: Formula.Same(S,A,R,V,E,g,h)) -> Formula.Same(S,A,R,V,E,f,h):
  match f g h:
    case Formula.Formula{p,b} Formula.Formula{q,c} Formula.Formula{r,d}:
      match first:
        case (e,maps): trans_path(S,A,R,V,E,p,q,r,e,b,d,c,maps,second)

def sym_at(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
           -p: S, -q: S, +b: Graph.Code<A(p),R(p),V,E>, +c: Graph.Code<A(q),R(q),V,E>,
           same: Formula.Same(S,A,R,V,E,Formula.Formula{p,b},Formula.Formula{q,c})) ->
    Formula.Same(S,A,R,V,E,Formula.Formula{q,c},Formula.Formula{p,b}):
  match same:
    case (e,maps): sym_path(S,A,R,V,E,p,q,e,b,c,maps)

def trans_at(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
             -p: S, -q: S, -r: S, +b: Graph.Code<A(p),R(p),V,E>, +c: Graph.Code<A(q),R(q),V,E>, +d: Graph.Code<A(r),R(r),V,E>,
             first: Formula.Same(S,A,R,V,E,Formula.Formula{p,b},Formula.Formula{q,c}),
             second: Formula.Same(S,A,R,V,E,Formula.Formula{q,c},Formula.Formula{r,d})) ->
    Formula.Same(S,A,R,V,E,Formula.Formula{p,b},Formula.Formula{r,d}):
  match first:
    case (e,maps): trans_path(S,A,R,V,E,p,q,r,e,b,d,c,maps,second)

def through_actual(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
                   -p: S, -q: S, +b: Graph.Code<A(p),R(p),V,E>, +c: Graph.Code<A(q),R(q),V,E>,
                   +actual_first: Formula.Code<S,A,R,V,E>, +actual_second: Formula.Code<S,A,R,V,E>,
                   first: Formula.Same(S,A,R,V,E,Formula.Formula{p,b},actual_first),
                   second: Formula.Same(S,A,R,V,E,Formula.Formula{q,c},actual_second),
                   same: Formula.Same(S,A,R,V,E,actual_first,actual_second)) ->
    Formula.Same(S,A,R,V,E,Formula.Formula{p,b},Formula.Formula{q,c}):
  match actual_first actual_second:
    case Formula.Formula{x,d} Formula.Formula{y,e}:
      trans_at(S,A,R,V,E,p,y,q,b,e,c,
        trans_at(S,A,R,V,E,p,x,y,b,d,e,first,same),sym_at(S,A,R,V,E,q,y,c,e,second))

# The supplied formulas are the actual results retained by Embed.Embedded.
# Their agreement witnesses connect them to the canonical fixed descriptions.
# [proof->req~formalcd-signature-extension~1]
def actual_injective(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                     -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
                     -V: Data, -E: Data, +code: Vocabulary.Code<S,A,R,include>, +p: Builtin.Symbol, +q: Builtin.Symbol,
                     +b: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E>, +c: Graph.Code<Arity.vertices(q),Arity.edges(q),V,E>,
                     +actual_first: Formula.Code<S,A,R,V,E>, +actual_second: Formula.Code<S,A,R,V,E>,
                     injective: Coherence.Reflect(Builtin.Symbol,S,include), at: Vocabulary.At<S,A,R,arity,include,code,q>,
                     first: Formula.Same(S,A,R,V,E,Formula.Formula{include(p),Embed.binding(S,A,R,include,V,E,code,p,b)},actual_first),
                     second: Formula.Same(S,A,R,V,E,Formula.Formula{include(q),Embed.binding(S,A,R,include,V,E,code,q,c)},actual_second),
                     same: Formula.Same(S,A,R,V,E,actual_first,actual_second)) ->
    Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,V,E,Formula.Formula{p,b},Formula.Formula{q,c}):
  Injective.formulas(S,A,R,arity,include,V,E,code,p,q,b,c,injective,at,
    through_actual(S,A,R,V,E,include(p),include(q),Embed.binding(S,A,R,include,V,E,code,p,b),
      Embed.binding(S,A,R,include,V,E,code,q,c),actual_first,actual_second,first,second,same))

def SameResults(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
                -V: Data, -E: Data, -target: Graph.Shape<V,E>, -code: Vocabulary.Code<S,A,R,include>,
                -p: Builtin.Symbol, -q: Builtin.Symbol,
                -b: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E>, -c: Graph.Code<Arity.vertices(q),Arity.edges(q),V,E>,
                first: Embed.Embedded<S,A,R,arity,include,V,E,target,code,p,b>,
                second: Embed.Embedded<S,A,R,arity,include,V,E,target,code,q,c>) -> Type:
  match first second:
    case Embed.Embedded{f,fv,fa} Embed.Embedded{g,gv,ga}:
      Formula.Same(S,A,R,V,E,f,g)

# Injectivity applies to the actual returned certified formulas.
# [proof->req~formalcd-signature-extension~1]
def embedded_injective(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                       -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
                       -V: Data, -E: Data, -target: Graph.Shape<V,E>, +code: Vocabulary.Code<S,A,R,include>,
                       +p: Builtin.Symbol, +q: Builtin.Symbol,
                       +b: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E>, +c: Graph.Code<Arity.vertices(q),Arity.edges(q),V,E>,
                       injective: Coherence.Reflect(Builtin.Symbol,S,include), at: Vocabulary.At<S,A,R,arity,include,code,q>,
                       first: Embed.Embedded<S,A,R,arity,include,V,E,target,code,p,b>,
                       second: Embed.Embedded<S,A,R,arity,include,V,E,target,code,q,c>,
                       same: SameResults(S,A,R,arity,include,V,E,target,code,p,q,b,c,first,second)) ->
    Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,V,E,Formula.Formula{p,b},Formula.Formula{q,c}):
  match first second:
    case Embed.Embedded{f,fv,fa} Embed.Embedded{g,gv,ga}:
      actual_injective(S,A,R,arity,include,V,E,code,p,q,b,c,f,g,injective,at,fa,ga,same)
