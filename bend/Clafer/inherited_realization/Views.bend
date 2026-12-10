import Base
import ./Core.bend as Core
import ../structural_semantics/Core.bend as EffCore
import ../structural_semantics/Structural.bend as Structural
import ../structural_semantics/Interpret.bend as Interpret
import ../compile_groups/Support.bend as GroupSupport
import ../mcs_family/Reference.bend as FamilyRef
import ../mcs_family/Family.bend as Family
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/admitted/Pair.bend as Pair
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch
import ../../DPGraph/isomorphism/Iso.bend as Iso
import ../../DPGraph/multiplicity/Batch.bend as Batch
import ../../DPGraph/multiplicity/Embedding.bend as Embedding
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/multiplicity/Range.bend as Range
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/support/Core.bend as Key

# SoSyM §5.3.4–5, §5.5 and Appendix 6 (D2/D4/D6): contextual field views,
# restricted containment/dereference spans, link-forget injectivity (Q1),
# scope transport, and inherited child-object correspondence.

# ============================================================================
# Section 1: Contextual View, Contains, Deref & Basic Set/Ownership Laws
# ============================================================================

# [impl->req~clafer-inherited-realization~1]
type View<+n: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -f: Index.At(n), -q: Index.At(n), -x: U> is Data:
  View{
    +in_f: Structural.InHead(n,U,s,f,x),
    +par: U,
    +in_cont: Structural.InContains(n,U,s,f,par,x),
    +par_in_q: Structural.InHead(n,U,s,q,par)
  }

# [impl->req~clafer-inherited-realization~1]
type Contains<+n: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -f: Index.At(n), -q: Index.At(n), -p: U, -x: U> is Data:
  Contains{
    +p_in_q: Structural.InHead(n,U,s,q,p),
    +in_cont: Structural.InContains(n,U,s,f,p,x)
  }

# [impl->req~clafer-inherited-realization~1]
type Deref<+n: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -f: Index.At(n), -q: Index.At(n), -x: U, -t: U> is Data:
  Deref{
    +in_view: View<n,U,s,f,q,x>,
    +in_deref: Structural.InDeref(n,U,s,f,x,t)
  }

def some_idx_inj(-n: Nat, +a: Index.At(n), +b: Index.At(n),
    h: {Some{a} == Some{b} : Maybe<&2,Index.At(n)>}) -> {a == b : Index.At(n)}:
  Equal.cong(Maybe<&2,Index.At(n)>,Index.At(n),o => FamilyRef.get(Index.At(n),o,a),Some{a},Some{b},h)

def cast_contains_u(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>, +f: Index.At(n),
    -p1: U, -p2: U, -x1: U, -x2: U,
    ep: {p1 == p2 : U}, ex: {x1 == x2 : U},
    h: Structural.InContains(n,U,s,f,p1,x1)) -> Structural.InContains(n,U,s,f,p2,x2):
  %ep : Structural.InContains(n,U,s,f,_,x2)
  %ex : Structural.InContains(n,U,s,f,p1,_)
  h

def cast_deref_u(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>, +f: Index.At(n),
    -x1: U, -x2: U, -t1: U, -t2: U,
    ex: {x1 == x2 : U}, et: {t1 == t2 : U},
    h: Structural.InDeref(n,U,s,f,x1,t1)) -> Structural.InDeref(n,U,s,f,x2,t2):
  %ex : Structural.InDeref(n,U,s,f,_,t2)
  %et : Structural.InDeref(n,U,s,f,x1,_)
  h

# [proof->req~clafer-inherited-realization~1]
def view_subset(+n: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -f: Index.At(n), -q: Index.At(n), -x: U,
    v: View<n,U,s,f,q,x>) -> Structural.InHead(n,U,s,f,x):
  match v:
    case View{in_f,par,in_cont,par_in_q}: in_f

# [proof->req~clafer-inherited-realization~1]
def view_mono(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n), +p: Index.At(n),
    h: @+y: U -> Structural.InHead(n,U,s,q,y) -> Structural.InHead(n,U,s,p,y),
    -x: U, v: View<n,U,s,f,q,x>) -> View<n,U,s,f,p,x>:
  match v:
    case View{in_f,par,in_cont,par_in_q}:
      View{in_f,par,in_cont,h(par,par_in_q)}

# [proof->req~clafer-inherited-realization~1]
def same_parent_fiber_to(+n: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -f: Index.At(n), -q: Index.At(n), -p: Index.At(n), -x: U, -y: U,
    hp: Structural.InHead(n,U,s,p,x),
    c: Contains<n,U,s,f,q,x,y>) -> Contains<n,U,s,f,p,x,y>:
  match c:
    case Contains{hq,in_cont}: Contains{hp,in_cont}

# [proof->req~clafer-inherited-realization~1]
def same_parent_fiber_of(+n: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -f: Index.At(n), -q: Index.At(n), -p: Index.At(n), -x: U, -y: U,
    hq: Structural.InHead(n,U,s,q,x),
    c: Contains<n,U,s,f,p,x,y>) -> Contains<n,U,s,f,q,x,y>:
  match c:
    case Contains{hp,in_cont}: Contains{hq,in_cont}

def disjoint_views_use(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n), +r: Index.At(n), +x: U,
    +a: U, ha: Structural.InContains(n,U,s,f,a,x), hqa: Structural.InHead(n,U,s,q,a),
    +b: U, hb: Structural.InContains(n,U,s,f,b,x), hrb: Structural.InHead(n,U,s,r,b),
    disj: @+u: U -> Structural.InHead(n,U,s,q,u) -> Structural.InHead(n,U,s,r,u) -> Empty,
    up: Structural.UniqueParent(n,U,s,f,x)) -> Empty:
  match up:
    case (p0,(hp0,uniq)):
      +hab: {a == b : U} = uniq(a,b,ha,hb)
      disj(a,hqa,Structural.member_cast_u(U,Structural.head_at(n,U,s,r),b,a,Equal.sym(U,a,b,hab),hrb))

# [proof->req~clafer-inherited-realization~1]
def disjoint_views(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    parents: Structural.Parents(n,U,Core.eff(n,m),s),
    +f: Index.At(n), +p: Index.At(n), +q: Index.At(n), +r: Index.At(n),
    +hf: {EffCore.row_parent(n,Core.eff(n,m),f) == Some{p} : Maybe<&2,Index.At(n)>},
    disj: @+u: U -> Structural.InHead(n,U,s,q,u) -> Structural.InHead(n,U,s,r,u) -> Empty,
    +x: U, vq: View<n,U,s,f,q,x>, vr: View<n,U,s,f,r,x>) -> Empty:
  match vq:
    case View{hx,a,ha,hqa}:
      match vr:
        case View{hx2,b,hb,hrb}:
          disjoint_views_use(n,U,s,f,q,r,x,a,ha,hqa,b,hb,hrb,disj,parents(f,p,hf,x,hx))

def view_cover_finish(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), -I: Data, -contexts: I -> Index.At(n),
    +x: U, +hx: Structural.InHead(n,U,s,f,x), +y: U, +hy: Structural.InContains(n,U,s,f,y,x),
    cov: &j: I -> Structural.InHead(n,U,s,contexts(j),y)) ->
    (&j: I -> View<n,U,s,f,contexts(j),x>):
  match cov:
    case (j,hj): (j,View{hx,y,hy,hj})

def view_cover_c_go(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +p: Index.At(n),
    +hf: {EffCore.row_parent(n,Core.eff(n,m),f) == Some{p} : Maybe<&2,Index.At(n)>},
    -I: Data, -contexts: I -> Index.At(n),
    cover: @+u: U -> Structural.InHead(n,U,s,p,u) -> (&j: I -> Structural.InHead(n,U,s,contexts(j),u)),
    +x: U, +hx: Structural.InHead(n,U,s,f,x), +y: U, +hy: Structural.InContains(n,U,s,f,y,x),
    +c: Index.At(n), +hc: {EffCore.row_parent(n,Core.eff(n,m),f) == Some{c} : Maybe<&2,Index.At(n)>},
    hcy: Structural.InHead(n,U,s,c,y)) ->
    (&j: I -> View<n,U,s,f,contexts(j),x>):
  +he: {c == p : Index.At(n)} =
    some_idx_inj(n,c,p,Equal.trans(Maybe<&2,Index.At(n)>,Some{c},EffCore.row_parent(n,Core.eff(n,m),f),Some{p},
      Equal.sym(Maybe<&2,Index.At(n)>,EffCore.row_parent(n,Core.eff(n,m),f),Some{c},hc),hf))
  view_cover_finish(n,U,s,f,I,contexts,x,hx,y,hy,
    cover(y,Structural.cast_in_head_decl(n,U,s,c,p,y,he,hcy)))

def view_cover_ct(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +p: Index.At(n),
    +hf: {EffCore.row_parent(n,Core.eff(n,m),f) == Some{p} : Maybe<&2,Index.At(n)>},
    -I: Data, -contexts: I -> Index.At(n),
    cover: @+u: U -> Structural.InHead(n,U,s,p,u) -> (&j: I -> Structural.InHead(n,U,s,contexts(j),u)),
    +x: U, +hx: Structural.InHead(n,U,s,f,x), +y: U, +hy: Structural.InContains(n,U,s,f,y,x),
    tres: Structural.InHead(n,U,s,f,x) &
      (&c: Index.At(n) -> ({EffCore.row_parent(n,Core.eff(n,m),f) == Some{c} : Maybe<&2,Index.At(n)>} & Structural.InHead(n,U,s,c,y)))) ->
    (&j: I -> View<n,U,s,f,contexts(j),x>):
  match tres:
    case (hx2,(c,(hc,hcy))):
      view_cover_c_go(n,U,m,s,f,p,hf,I,contexts,cover,x,hx,y,hy,c,hc,hcy)

def view_cover_y_go(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    ct: Structural.ContainsTyped(n,U,Core.eff(n,m),s),
    +f: Index.At(n), +p: Index.At(n),
    +hf: {EffCore.row_parent(n,Core.eff(n,m),f) == Some{p} : Maybe<&2,Index.At(n)>},
    -I: Data, -contexts: I -> Index.At(n),
    cover: @+u: U -> Structural.InHead(n,U,s,p,u) -> (&j: I -> Structural.InHead(n,U,s,contexts(j),u)),
    +x: U, +hx: Structural.InHead(n,U,s,f,x), +y: U, +hy: Structural.InContains(n,U,s,f,y,x)) ->
    (&j: I -> View<n,U,s,f,contexts(j),x>):
  view_cover_ct(n,U,m,s,f,p,hf,I,contexts,cover,x,hx,y,hy,ct(f,y,x,hy))

def view_cover_up(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    ct: Structural.ContainsTyped(n,U,Core.eff(n,m),s),
    +f: Index.At(n), +p: Index.At(n),
    +hf: {EffCore.row_parent(n,Core.eff(n,m),f) == Some{p} : Maybe<&2,Index.At(n)>},
    -I: Data, -contexts: I -> Index.At(n),
    cover: @+u: U -> Structural.InHead(n,U,s,p,u) -> (&j: I -> Structural.InHead(n,U,s,contexts(j),u)),
    +x: U, +hx: Structural.InHead(n,U,s,f,x),
    up: Structural.UniqueParent(n,U,s,f,x)) ->
    (&j: I -> View<n,U,s,f,contexts(j),x>):
  match up:
    case (y,(hy,uniq)):
      view_cover_y_go(n,U,m,s,ct,f,p,hf,I,contexts,cover,x,hx,y,hy)

# [proof->req~clafer-inherited-realization~1]
def view_cover(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    typed: Structural.Typed(n,U,Core.eff(n,m),s),
    parents: Structural.Parents(n,U,Core.eff(n,m),s),
    +f: Index.At(n), +p: Index.At(n),
    +hf: {EffCore.row_parent(n,Core.eff(n,m),f) == Some{p} : Maybe<&2,Index.At(n)>},
    -I: Data, -contexts: I -> Index.At(n),
    cover: @+u: U -> Structural.InHead(n,U,s,p,u) -> (&j: I -> Structural.InHead(n,U,s,contexts(j),u)),
    +x: U, +hx: Structural.InHead(n,U,s,f,x)) ->
    (&j: I -> View<n,U,s,f,contexts(j),x>):
  match typed:
    case (ct,dt):
      view_cover_up(n,U,m,s,ct,f,p,hf,I,contexts,cover,x,hx,parents(f,p,hf,x,hx))

def abstract_parent_cover_finish(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +p: Index.At(n), +x: U, +hx: Structural.InHead(n,U,s,f,x),
    +y: U, +hy: Structural.InContains(n,U,s,f,y,x),
    wit: &c: Index.At(n) ->
      ({EffCore.row_super(n,Core.eff(n,m),c) == Some{p} : Maybe<&2,Index.At(n)>} & Structural.InHead(n,U,s,c,y))) ->
    (&c: Index.At(n) -> ({EffCore.row_super(n,Core.eff(n,m),c) == Some{p} : Maybe<&2,Index.At(n)>} & View<n,U,s,f,c,x>)):
  match wit:
    case (c,(hsup,hcy)): (c,(hsup,View{hx,y,hy,hcy}))

def abstract_parent_cover_c_go(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +p: Index.At(n),
    +hf: {EffCore.row_parent(n,Core.eff(n,m),f) == Some{p} : Maybe<&2,Index.At(n)>},
    cov_p: Structural.AbstractCoverAt(n,U,Core.eff(n,m),s,p),
    +x: U, +hx: Structural.InHead(n,U,s,f,x), +y: U, +hy: Structural.InContains(n,U,s,f,y,x),
    +c: Index.At(n), +hc: {EffCore.row_parent(n,Core.eff(n,m),f) == Some{c} : Maybe<&2,Index.At(n)>},
    hcy: Structural.InHead(n,U,s,c,y)) ->
    (&q: Index.At(n) -> ({EffCore.row_super(n,Core.eff(n,m),q) == Some{p} : Maybe<&2,Index.At(n)>} & View<n,U,s,f,q,x>)):
  +he: {c == p : Index.At(n)} =
    some_idx_inj(n,c,p,Equal.trans(Maybe<&2,Index.At(n)>,Some{c},EffCore.row_parent(n,Core.eff(n,m),f),Some{p},
      Equal.sym(Maybe<&2,Index.At(n)>,EffCore.row_parent(n,Core.eff(n,m),f),Some{c},hc),hf))
  abstract_parent_cover_finish(n,U,m,s,f,p,x,hx,y,hy,
    cov_p(y,Structural.cast_in_head_decl(n,U,s,c,p,y,he,hcy)))

def abstract_parent_cover_ct(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +p: Index.At(n),
    +hf: {EffCore.row_parent(n,Core.eff(n,m),f) == Some{p} : Maybe<&2,Index.At(n)>},
    cov_p: Structural.AbstractCoverAt(n,U,Core.eff(n,m),s,p),
    +x: U, +hx: Structural.InHead(n,U,s,f,x), +y: U, +hy: Structural.InContains(n,U,s,f,y,x),
    tres: Structural.InHead(n,U,s,f,x) &
      (&c: Index.At(n) -> ({EffCore.row_parent(n,Core.eff(n,m),f) == Some{c} : Maybe<&2,Index.At(n)>} & Structural.InHead(n,U,s,c,y)))) ->
    (&q: Index.At(n) -> ({EffCore.row_super(n,Core.eff(n,m),q) == Some{p} : Maybe<&2,Index.At(n)>} & View<n,U,s,f,q,x>)):
  match tres:
    case (hx2,(c,(hc,hcy))):
      abstract_parent_cover_c_go(n,U,m,s,f,p,hf,cov_p,x,hx,y,hy,c,hc,hcy)

def abstract_parent_cover_y_go(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    ct: Structural.ContainsTyped(n,U,Core.eff(n,m),s),
    +f: Index.At(n), +p: Index.At(n),
    +hf: {EffCore.row_parent(n,Core.eff(n,m),f) == Some{p} : Maybe<&2,Index.At(n)>},
    cov_p: Structural.AbstractCoverAt(n,U,Core.eff(n,m),s,p),
    +x: U, +hx: Structural.InHead(n,U,s,f,x), +y: U, +hy: Structural.InContains(n,U,s,f,y,x)) ->
    (&q: Index.At(n) -> ({EffCore.row_super(n,Core.eff(n,m),q) == Some{p} : Maybe<&2,Index.At(n)>} & View<n,U,s,f,q,x>)):
  abstract_parent_cover_ct(n,U,m,s,f,p,hf,cov_p,x,hx,y,hy,ct(f,y,x,hy))

def abstract_parent_cover_up(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    ct: Structural.ContainsTyped(n,U,Core.eff(n,m),s),
    +f: Index.At(n), +p: Index.At(n),
    +hf: {EffCore.row_parent(n,Core.eff(n,m),f) == Some{p} : Maybe<&2,Index.At(n)>},
    pair: Structural.AbstractCoverAt(n,U,Core.eff(n,m),s,p) & Structural.AbstractDisjointAt(n,U,Core.eff(n,m),s,p),
    +x: U, +hx: Structural.InHead(n,U,s,f,x),
    up: Structural.UniqueParent(n,U,s,f,x)) ->
    (&q: Index.At(n) -> ({EffCore.row_super(n,Core.eff(n,m),q) == Some{p} : Maybe<&2,Index.At(n)>} & View<n,U,s,f,q,x>)):
  match pair:
    case (cov_p,disj_p):
      match up:
        case (y,(hy,uniq)):
          abstract_parent_cover_y_go(n,U,m,s,ct,f,p,hf,cov_p,x,hx,y,hy)

# [proof->req~clafer-inherited-realization~1]
def abstract_parent_cover(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    typed: Structural.Typed(n,U,Core.eff(n,m),s),
    parents: Structural.Parents(n,U,Core.eff(n,m),s),
    abs: Core.Abstracts(n,U,m,s),
    +f: Index.At(n), +p: Index.At(n),
    +hf: {EffCore.row_parent(n,Core.eff(n,m),f) == Some{p} : Maybe<&2,Index.At(n)>},
    +hp: {Core.explicit_abstract_at(n,m,p) == True{} : Bool},
    +x: U, +hx: Structural.InHead(n,U,s,f,x)) ->
    (&q: Index.At(n) -> ({EffCore.row_super(n,Core.eff(n,m),q) == Some{p} : Maybe<&2,Index.At(n)>} & View<n,U,s,f,q,x>)):
  match typed:
    case (ct,dt):
      abstract_parent_cover_up(n,U,m,s,ct,f,p,hf,abs(p,hp),x,hx,parents(f,p,hf,x,hx))

# Scope transport, contextual uniqueness, and contextual multiplicity.
# [proof->req~clafer-inherited-realization~1]
def constraint_on_subtype(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +q: Index.At(n), +p: Index.At(n),
    +path: GroupSupport.Ancestor<Index.At(n),EffCore.core_family(n,Core.eff(n,m)),q,p>,
    inhs: Structural.Copies(Core.ancestor_steps(n,m,q,p,path),Structural.Inherits(n,U,Core.eff(n,m),s)),
    -body: U -> Type,
    h: @+x: U -> Structural.InHead(n,U,s,p,x) -> body(x),
    +x: U, hx: Structural.InHead(n,U,s,q,x)) -> body(x):
  h(x,Core.ancestor_subset(n,U,m,s,q,p,path,inhs,x,hx))

# [proof->req~clafer-inherited-realization~1]
def constraint_on_view(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n), -body: U -> Type,
    h: @+x: U -> Structural.InHead(n,U,s,f,x) -> body(x),
    +x: U, hx: View<n,U,s,f,q,x>) -> body(x):
  h(x,view_subset(n,U,s,f,q,x,hx))

def contains_in_cont(+n: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -f: Index.At(n), -q: Index.At(n), -p: U, -x: U,
    c: Contains<n,U,s,f,q,p,x>) -> Structural.InContains(n,U,s,f,p,x):
  match c:
    case Contains{hq,hc}: hc

def deref_in_deref(+n: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -f: Index.At(n), -q: Index.At(n), -x: U, -t: U,
    d: Deref<n,U,s,f,q,x,t>) -> Structural.InDeref(n,U,s,f,x,t):
  match d:
    case Deref{vx,hd}: hd

def context_parents_use(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n), +x: U,
    +y: U, +hy: Structural.InContains(n,U,s,f,y,x), +hq: Structural.InHead(n,U,s,q,y),
    up: Structural.UniqueParent(n,U,s,f,x)) ->
    (&y0: U -> (Contains<n,U,s,f,q,y0,x> & (@+z: U -> Contains<n,U,s,f,q,z,x> -> {z == y0 : U}))):
  match up:
    case (p0,(hp0,uniq)):
      (y,(Contains{hq,hy},z => hz => uniq(z,y,contains_in_cont(n,U,s,f,q,z,x,hz),hy)))

# [proof->req~clafer-inherited-realization~1]
def context_parents(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    parents: Structural.Parents(n,U,Core.eff(n,m),s),
    +f: Index.At(n), +p: Index.At(n), +q: Index.At(n),
    +hf: {EffCore.row_parent(n,Core.eff(n,m),f) == Some{p} : Maybe<&2,Index.At(n)>},
    +x: U, hx: View<n,U,s,f,q,x>) ->
    (&y: U -> (Contains<n,U,s,f,q,y,x> & (@+z: U -> Contains<n,U,s,f,q,z,x> -> {z == y : U}))):
  match hx:
    case View{in_f,y,hy,hq}:
      context_parents_use(n,U,s,f,q,x,y,hy,hq,parents(f,p,hf,x,in_f))

def context_refs_go(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n), +x: U, +vx: View<n,U,s,f,q,x>,
    +y: U, +hy: Structural.InDeref(n,U,s,f,x,y),
    uniq: @+t1: U -> @+t2: U -> Structural.InDeref(n,U,s,f,x,t1) -> Structural.InDeref(n,U,s,f,x,t2) -> {t1 == t2 : U}) ->
    (&y0: U -> (Deref<n,U,s,f,q,x,y0> & (@+z: U -> Deref<n,U,s,f,q,x,z> -> {z == y0 : U}))):
  (y,(Deref{vx,hy},z => hz => uniq(z,y,deref_in_deref(n,U,s,f,q,x,z,hz),hy)))

def context_refs_use(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n), +x: U, +vx: View<n,U,s,f,q,x>,
    ud: Structural.UniqueDeref(n,U,s,f,x)) ->
    (&y: U -> (Deref<n,U,s,f,q,x,y> & (@+z: U -> Deref<n,U,s,f,q,x,z> -> {z == y : U}))):
  match ud:
    case (y,(hy,uniq)): context_refs_go(n,U,s,f,q,x,vx,y,hy,uniq)

# [proof->req~clafer-inherited-realization~1]
def context_references(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    refs: Structural.References(n,U,Core.eff(n,m),s),
    +f: Index.At(n), +t: Index.At(n), +q: Index.At(n),
    +hf: {EffCore.row_target(n,Core.eff(n,m),f) == Some{t} : Maybe<&2,Index.At(n)>},
    +x: U, +hx: View<n,U,s,f,q,x>) ->
    (&y: U -> (Deref<n,U,s,f,q,x,y> & (@+z: U -> Deref<n,U,s,f,q,x,z> -> {z == y : U}))):
  context_refs_use(n,U,s,f,q,x,hx,refs(f,t,hf,x,view_subset(n,U,s,f,q,x,hx)))

# ViewContainsFiber & Range.transport for context_multiplicity.
type ViewContainsFiber<+n: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -f: Index.At(n), -q: Index.At(n), -p: U> is Data:
  ViewContainsFiber{
    +obj: U,
    +mem: Contains<n,U,s,f,q,p,obj>
  }

def view_contains_fiber_obj(+n: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -f: Index.At(n), -q: Index.At(n), -p: U, w: ViewContainsFiber<n,U,s,f,q,p>) -> U:
  match w:
    case ViewContainsFiber{obj,mem}: obj

def view_contains_fiber_key(+n: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -f: Index.At(n), -q: Index.At(n), -p: U) -> Fn.Code<ViewContainsFiber<n,U,s,f,q,p>,U>:
  Fn.Code{view_contains_fiber_obj(n,U,s,f,q,p)}

def cfib_to_vfib(+n: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -f: Index.At(n), -q: Index.At(n), -x: U,
    +hx: Structural.InHead(n,U,s,q,x),
    w: Structural.ContainsFiber<n,U,s,f,x>) -> ViewContainsFiber<n,U,s,f,q,x>:
  match w:
    case Structural.ContainsFiber{obj,mem}: ViewContainsFiber{obj,Contains{hx,mem}}

def cfib_to_vfib_key(+n: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -f: Index.At(n), -q: Index.At(n), -x: U,
    +hx: Structural.InHead(n,U,s,q,x),
    +w: Structural.ContainsFiber<n,U,s,f,x>) ->
    {Structural.contains_fiber_obj(n,U,s,f,x,w) ==
     view_contains_fiber_obj(n,U,s,f,q,x,cfib_to_vfib(n,U,s,f,q,x,hx,w)) : U}:
  match w:
    case Structural.ContainsFiber{obj,mem}: {==}

def vfib_to_cfib(+n: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -f: Index.At(n), -q: Index.At(n), -x: U,
    w: ViewContainsFiber<n,U,s,f,q,x>) -> Structural.ContainsFiber<n,U,s,f,x>:
  match w:
    case ViewContainsFiber{obj,Contains{hx,mem}}: Structural.ContainsFiber{obj,mem}

def vfib_to_cfib_key(+n: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -f: Index.At(n), -q: Index.At(n), -x: U,
    +w: ViewContainsFiber<n,U,s,f,q,x>) ->
    {view_contains_fiber_obj(n,U,s,f,q,x,w) ==
     Structural.contains_fiber_obj(n,U,s,f,x,vfib_to_cfib(n,U,s,f,q,x,w)) : U}:
  match w:
    case ViewContainsFiber{obj,Contains{hx,mem}}: {==}

def key_eq_code(-H: Data, -K: Data, -U: Data, fh: Fn.Code<H,U>, fk: Fn.Code<K,U>) -> Iso.Code<H,K>:
  match fh fk:
    case Fn.Code{ffh} Fn.Code{ffk}:
      Iso.Code{a => b => {ffh(a) == ffk(b) : U}}

def key_eq_out(-H: Data, -K: Data, -U: Data, +fh: Fn.Code<H,U>, +fk: Fn.Code<K,U>,
    +x1: H, +x2: H, +y1: K, +y2: K,
    same: Key.Same(H,U,fh,x1,x2),
    r1: Iso.Rel<Unit,Unit,H,K,Embedding.point(H),Embedding.point(K),key_eq_code(H,K,U,fh,fk),x1,y1>,
    r2: Iso.Rel<Unit,Unit,H,K,Embedding.point(H),Embedding.point(K),key_eq_code(H,K,U,fh,fk),x2,y2>) ->
    Key.Same(K,U,fk,y1,y2):
  match fh fk:
    case Fn.Code{ffh} Fn.Code{ffk}:
      Structural.with_iso_rel(Unit,Unit,H,K,Embedding.point(H),Embedding.point(K),
        Iso.Code{a => b => {ffh(a) == ffk(b) : U}},x1,y1,{ffk(y1) == ffk(y2) : U},r1,c1 => e1 =>
      Structural.with_iso_rel(Unit,Unit,H,K,Embedding.point(H),Embedding.point(K),
        Iso.Code{a => b => {ffh(a) == ffk(b) : U}},x2,y2,{ffk(y1) == ffk(y2) : U},r2,c2 => e2 =>
        Equal.trans(U,ffk(y1),ffh(x1),ffk(y2),
          Equal.sym(U,ffh(x1),ffk(y1),Structural.unwrap_iso_witness({ffh(x1) == ffk(y1) : U},c1)),
          Equal.trans(U,ffh(x1),ffh(x2),ffk(y2),same,
            Structural.unwrap_iso_witness({ffh(x2) == ffk(y2) : U},c2)))))

def key_eq_into(-H: Data, -K: Data, -U: Data, +fh: Fn.Code<H,U>, +fk: Fn.Code<K,U>,
    +x1: H, +x2: H, +y1: K, +y2: K,
    same: Key.Same(K,U,fk,y1,y2),
    r1: Iso.Rel<Unit,Unit,H,K,Embedding.point(H),Embedding.point(K),key_eq_code(H,K,U,fh,fk),x1,y1>,
    r2: Iso.Rel<Unit,Unit,H,K,Embedding.point(H),Embedding.point(K),key_eq_code(H,K,U,fh,fk),x2,y2>) ->
    Key.Same(H,U,fh,x1,x2):
  match fh fk:
    case Fn.Code{ffh} Fn.Code{ffk}:
      Structural.with_iso_rel(Unit,Unit,H,K,Embedding.point(H),Embedding.point(K),
        Iso.Code{a => b => {ffh(a) == ffk(b) : U}},x1,y1,{ffh(x1) == ffh(x2) : U},r1,c1 => e1 =>
      Structural.with_iso_rel(Unit,Unit,H,K,Embedding.point(H),Embedding.point(K),
        Iso.Code{a => b => {ffh(a) == ffk(b) : U}},x2,y2,{ffh(x1) == ffh(x2) : U},r2,c2 => e2 =>
        Equal.trans(U,ffh(x1),ffk(y1),ffh(x2),
          Structural.unwrap_iso_witness({ffh(x1) == ffk(y1) : U},c1),
          Equal.trans(U,ffk(y1),ffk(y2),ffh(x2),same,
            Equal.sym(U,ffh(x2),ffk(y2),Structural.unwrap_iso_witness({ffh(x2) == ffk(y2) : U},c2))))))

def cfib_to_vfib_batch_step(+n: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -f: Index.At(n), -q: Index.At(n), -x: U, +hx: Structural.InHead(n,U,s,q,x),
    +p: Nat, +w: Structural.ContainsFiber<n,U,s,f,x>,
    +wt: Finite.Vec(Structural.ContainsFiber<n,U,s,f,x>,p),
    rec: Batch.ForwardAt(Unit,Unit,Structural.ContainsFiber<n,U,s,f,x>,ViewContainsFiber<n,U,s,f,q,x>,
      Embedding.point(Structural.ContainsFiber<n,U,s,f,x>),Embedding.point(ViewContainsFiber<n,U,s,f,q,x>),
      key_eq_code(Structural.ContainsFiber<n,U,s,f,x>,ViewContainsFiber<n,U,s,f,q,x>,U,
        Structural.contains_fiber_key(n,U,s,f,x),view_contains_fiber_key(n,U,s,f,q,x)),p,wt)) ->
    Batch.ForwardAt(Unit,Unit,Structural.ContainsFiber<n,U,s,f,x>,ViewContainsFiber<n,U,s,f,q,x>,
      Embedding.point(Structural.ContainsFiber<n,U,s,f,x>),Embedding.point(ViewContainsFiber<n,U,s,f,q,x>),
      key_eq_code(Structural.ContainsFiber<n,U,s,f,x>,ViewContainsFiber<n,U,s,f,q,x>,U,
        Structural.contains_fiber_key(n,U,s,f,x),view_contains_fiber_key(n,U,s,f,q,x)),1n+p,Finite.Cell{w,wt}):
  match rec:
    case (+ys,rels):
      (Finite.Cell{cfib_to_vfib(n,U,s,f,q,x,hx,w),ys},
       Finite.Cell{Iso.Rel{Iso.Witness{cfib_to_vfib_key(n,U,s,f,q,x,hx,w)},Ends.Ends{{==},{==}}},rels})

def cfib_to_vfib_batch(+n: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -f: Index.At(n), -q: Index.At(n), -x: U, +hx: Structural.InHead(n,U,s,q,x),
    +len: Nat, +ws: Finite.Vec(Structural.ContainsFiber<n,U,s,f,x>,len)) ->
    Batch.ForwardAt(Unit,Unit,Structural.ContainsFiber<n,U,s,f,x>,ViewContainsFiber<n,U,s,f,q,x>,
      Embedding.point(Structural.ContainsFiber<n,U,s,f,x>),Embedding.point(ViewContainsFiber<n,U,s,f,q,x>),
      key_eq_code(Structural.ContainsFiber<n,U,s,f,x>,ViewContainsFiber<n,U,s,f,q,x>,U,
        Structural.contains_fiber_key(n,U,s,f,x),view_contains_fiber_key(n,U,s,f,q,x)),len,ws):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+p:
      match ws:
        case Finite.Cell{w,wt}:
          cfib_to_vfib_batch_step(n,U,s,f,q,x,hx,p,w,wt,cfib_to_vfib_batch(n,U,s,f,q,x,hx,p,wt))

def vfib_to_cfib_batch_step(+n: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -f: Index.At(n), -q: Index.At(n), -x: U,
    +p: Nat, +w: ViewContainsFiber<n,U,s,f,q,x>,
    +wt: Finite.Vec(ViewContainsFiber<n,U,s,f,q,x>,p),
    rec: Batch.ForwardAt(Unit,Unit,ViewContainsFiber<n,U,s,f,q,x>,Structural.ContainsFiber<n,U,s,f,x>,
      Embedding.point(ViewContainsFiber<n,U,s,f,q,x>),Embedding.point(Structural.ContainsFiber<n,U,s,f,x>),
      key_eq_code(ViewContainsFiber<n,U,s,f,q,x>,Structural.ContainsFiber<n,U,s,f,x>,U,
        view_contains_fiber_key(n,U,s,f,q,x),Structural.contains_fiber_key(n,U,s,f,x)),p,wt)) ->
    Batch.ForwardAt(Unit,Unit,ViewContainsFiber<n,U,s,f,q,x>,Structural.ContainsFiber<n,U,s,f,x>,
      Embedding.point(ViewContainsFiber<n,U,s,f,q,x>),Embedding.point(Structural.ContainsFiber<n,U,s,f,x>),
      key_eq_code(ViewContainsFiber<n,U,s,f,q,x>,Structural.ContainsFiber<n,U,s,f,x>,U,
        view_contains_fiber_key(n,U,s,f,q,x),Structural.contains_fiber_key(n,U,s,f,x)),1n+p,Finite.Cell{w,wt}):
  match rec:
    case (+ys,rels):
      (Finite.Cell{vfib_to_cfib(n,U,s,f,q,x,w),ys},
       Finite.Cell{Iso.Rel{Iso.Witness{vfib_to_cfib_key(n,U,s,f,q,x,w)},Ends.Ends{{==},{==}}},rels})

def vfib_to_cfib_batch(+n: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -f: Index.At(n), -q: Index.At(n), -x: U,
    +len: Nat, +ws: Finite.Vec(ViewContainsFiber<n,U,s,f,q,x>,len)) ->
    Batch.ForwardAt(Unit,Unit,ViewContainsFiber<n,U,s,f,q,x>,Structural.ContainsFiber<n,U,s,f,x>,
      Embedding.point(ViewContainsFiber<n,U,s,f,q,x>),Embedding.point(Structural.ContainsFiber<n,U,s,f,x>),
      key_eq_code(ViewContainsFiber<n,U,s,f,q,x>,Structural.ContainsFiber<n,U,s,f,x>,U,
        view_contains_fiber_key(n,U,s,f,q,x),Structural.contains_fiber_key(n,U,s,f,x)),len,ws):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+p:
      match ws:
        case Finite.Cell{w,wt}:
          vfib_to_cfib_batch_step(n,U,s,f,q,x,p,w,wt,vfib_to_cfib_batch(n,U,s,f,q,x,p,wt))

# [proof->req~clafer-inherited-realization~1]
def context_multiplicity(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    mult: Structural.Multiplicities(n,U,Core.eff(n,m),s),
    +f: Index.At(n), +p: Index.At(n), +q: Index.At(n),
    +hf: {EffCore.row_parent(n,Core.eff(n,m),f) == Some{p} : Maybe<&2,Index.At(n)>},
    +path: GroupSupport.Ancestor<Index.At(n),EffCore.core_family(n,Core.eff(n,m)),q,p>,
    inhs: Structural.Copies(Core.ancestor_steps(n,m,q,p,path),Structural.Inherits(n,U,Core.eff(n,m),s)),
    +x: U, +hx: Structural.InHead(n,U,s,q,x)) ->
    Range.InRange(ViewContainsFiber<n,U,s,f,q,x>,U,
      view_contains_fiber_key(n,U,s,f,q,x),EffCore.row_mult(n,Core.eff(n,m),f)):
  +fc: Fn.Code<Structural.ContainsFiber<n,U,s,f,x>,U> = Structural.contains_fiber_key(n,U,s,f,x)
  +fv: Fn.Code<ViewContainsFiber<n,U,s,f,q,x>,U> = view_contains_fiber_key(n,U,s,f,q,x)
  Range.transport(
    Structural.ContainsFiber<n,U,s,f,x>,ViewContainsFiber<n,U,s,f,q,x>,U,U,fc,fv,
    EffCore.row_mult(n,Core.eff(n,m),f),
    Embedding.Embedding{
      key_eq_code(Structural.ContainsFiber<n,U,s,f,x>,ViewContainsFiber<n,U,s,f,q,x>,U,fc,fv),
      len => ws => cfib_to_vfib_batch(n,U,s,f,q,x,hx,len,ws),
      x1 => x2 => y1 => y2 => same => r1 => r2 =>
        key_eq_out(Structural.ContainsFiber<n,U,s,f,x>,ViewContainsFiber<n,U,s,f,q,x>,U,fc,fv,x1,x2,y1,y2,same,r1,r2),
      x1 => x2 => y1 => y2 => same => r1 => r2 =>
        key_eq_into(Structural.ContainsFiber<n,U,s,f,x>,ViewContainsFiber<n,U,s,f,q,x>,U,fc,fv,x1,x2,y1,y2,same,r1,r2)
    },
    Embedding.Embedding{
      key_eq_code(ViewContainsFiber<n,U,s,f,q,x>,Structural.ContainsFiber<n,U,s,f,x>,U,fv,fc),
      len => ws => vfib_to_cfib_batch(n,U,s,f,q,x,len,ws),
      x1 => x2 => y1 => y2 => same => r1 => r2 =>
        key_eq_out(ViewContainsFiber<n,U,s,f,q,x>,Structural.ContainsFiber<n,U,s,f,x>,U,fv,fc,x1,x2,y1,y2,same,r1,r2),
      x1 => x2 => y1 => y2 => same => r1 => r2 =>
        key_eq_into(ViewContainsFiber<n,U,s,f,q,x>,Structural.ContainsFiber<n,U,s,f,x>,U,fv,fc,x1,x2,y1,y2,same,r1,r2)
    },
    mult(f,p,hf,x,Core.ancestor_subset(n,U,m,s,q,p,path,inhs,x,hx)))

# Contextual agreement and inherited child-object view correspondence.
def deref_agrees_use(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +x: U, +y: U, +z: U,
    hy: Structural.InDeref(n,U,s,f,x,y), hz: Structural.InDeref(n,U,s,f,x,z),
    ud: Structural.UniqueDeref(n,U,s,f,x)) -> {y == z : U}:
  match ud:
    case (t0,(ht0,uniq)): uniq(y,z,hy,hz)

# [proof->req~clafer-inherited-realization~1]
def deref_agrees(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    refs: Structural.References(n,U,Core.eff(n,m),s),
    +f: Index.At(n), +q: Index.At(n), +t: Index.At(n),
    +hf: {EffCore.row_target(n,Core.eff(n,m),f) == Some{t} : Maybe<&2,Index.At(n)>},
    +x: U, +y: U, +z: U,
    hv: Deref<n,U,s,f,q,x,y>, hz: Structural.InDeref(n,U,s,f,x,z)) -> {y == z : U}:
  match hv:
    case Deref{vx,hy}:
      deref_agrees_use(n,U,s,f,x,y,z,hy,hz,refs(f,t,hf,x,view_subset(n,U,s,f,q,x,vx)))

def owner_agrees_use(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +x: U, +y: U, +z: U,
    hy: Structural.InContains(n,U,s,f,y,x), hz: Structural.InContains(n,U,s,f,z,x),
    up: Structural.UniqueParent(n,U,s,f,x)) -> {y == z : U}:
  match up:
    case (p0,(hp0,uniq)): uniq(y,z,hy,hz)

# [proof->req~clafer-inherited-realization~1]
def owner_agrees(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    parents: Structural.Parents(n,U,Core.eff(n,m),s),
    +f: Index.At(n), +p: Index.At(n),
    +hf: {EffCore.row_parent(n,Core.eff(n,m),f) == Some{p} : Maybe<&2,Index.At(n)>},
    +x: U, +y: U, +z: U,
    hx: Structural.InHead(n,U,s,f,x),
    hy: Structural.InContains(n,U,s,f,y,x), hz: Structural.InContains(n,U,s,f,z,x)) -> {y == z : U}:
  owner_agrees_use(n,U,s,f,x,y,z,hy,hz,parents(f,p,hf,x,hx))

def child_view_to_gen(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>,
    +s: Structural.Configuration<n,U>, +q: Index.At(n), +x: U, +y: U,
    hx: Structural.InHead(n,U,s,q,x),
    ch: GroupSupport.ChildObjects(n,U,fam,s,q,x,y)) ->
    (&a: Index.At(n) ->
      (GroupSupport.Ancestor<Index.At(n),fam,q,a> &
       (&f: Index.At(n) -> (Family.ParentAt(Index.At(n),fam,f,Some{a}) & Contains<n,U,s,f,q,x,y>)))):
  match ch:
    case (GroupSupport.ChildObjectWitness{a,ha,f,hf,y0,hcont},hy0):
      (a,(ha,(f,(hf,Contains{hx,cast_contains_u(n,U,s,f,x,x,y0,y,{==},hy0,hcont)}))))

# [proof->req~clafer-inherited-realization~1]
def child_view_to(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +q: Index.At(n), +x: U, +y: U, hx: Structural.InHead(n,U,s,q,x),
    ch: GroupSupport.ChildObjects(n,U,EffCore.core_family(n,Core.eff(n,m)),s,q,x,y)) ->
    (&a: Index.At(n) ->
      (GroupSupport.Ancestor<Index.At(n),EffCore.core_family(n,Core.eff(n,m)),q,a> &
       (&f: Index.At(n) ->
         ({EffCore.row_parent(n,Core.eff(n,m),f) == Some{a} : Maybe<&2,Index.At(n)>} &
          Contains<n,U,s,f,q,x,y>)))):
  child_view_to_gen(n,U,EffCore.core_family(n,Core.eff(n,m)),s,q,x,y,hx,ch)

# [proof->req~clafer-inherited-realization~1]
def child_view_of(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +q: Index.At(n), +x: U, +y: U,
    ex: &a: Index.At(n) ->
      (GroupSupport.Ancestor<Index.At(n),EffCore.core_family(n,Core.eff(n,m)),q,a> &
       (&f: Index.At(n) ->
         ({EffCore.row_parent(n,Core.eff(n,m),f) == Some{a} : Maybe<&2,Index.At(n)>} &
          Contains<n,U,s,f,q,x,y>)))) ->
    GroupSupport.ChildObjects(n,U,EffCore.core_family(n,Core.eff(n,m)),s,q,x,y):
  match ex:
    case (a,(ha,(f,(hf,Contains{hx,hcont})))):
      (GroupSupport.ChildObjectWitness{a,ha,f,hf,y,hcont},{==})

# ============================================================================
# Section 2: Restricted Spans, Inverse/Commutation, Link Injectivity & Red
# ============================================================================

def rlink_au(-U: Data, -src: Vertex.Code<U>, -dst: Vertex.Code<U>, -rel: Vertex.Code<Pair.LinkPair<U,U>>,
    l: Interpret.RestrictedLink<U,src,dst,rel>) -> U:
  match l:
    case Interpret.RestrictedLink{a,b,au,bu,oa,ob,ir}: au

def rlink_bu(-U: Data, -src: Vertex.Code<U>, -dst: Vertex.Code<U>, -rel: Vertex.Code<Pair.LinkPair<U,U>>,
    l: Interpret.RestrictedLink<U,src,dst,rel>) -> U:
  match l:
    case Interpret.RestrictedLink{a,b,au,bu,oa,ob,ir}: bu

def rlink_oa(-U: Data, -src: Vertex.Code<U>, -dst: Vertex.Code<U>, -rel: Vertex.Code<Pair.LinkPair<U,U>>,
    +l: Interpret.RestrictedLink<U,src,dst,rel>) ->
    Interpret.CarrierOwned(U,src,Interpret.rlink_left(U,src,dst,rel,l),rlink_au(U,src,dst,rel,l)):
  match l:
    case Interpret.RestrictedLink{a,b,au,bu,oa,ob,ir}: oa

def rlink_ob(-U: Data, -src: Vertex.Code<U>, -dst: Vertex.Code<U>, -rel: Vertex.Code<Pair.LinkPair<U,U>>,
    +l: Interpret.RestrictedLink<U,src,dst,rel>) ->
    Interpret.CarrierOwned(U,dst,Interpret.rlink_right(U,src,dst,rel,l),rlink_bu(U,src,dst,rel,l)):
  match l:
    case Interpret.RestrictedLink{a,b,au,bu,oa,ob,ir}: ob

def rlink_ir(-U: Data, -src: Vertex.Code<U>, -dst: Vertex.Code<U>, -rel: Vertex.Code<Pair.LinkPair<U,U>>,
    +l: Interpret.RestrictedLink<U,src,dst,rel>) ->
    Structural.Member<Pair.LinkPair<U,U>,rel,Pair.LinkPair{rlink_au(U,src,dst,rel,l),rlink_bu(U,src,dst,rel,l)}>:
  match l:
    case Interpret.RestrictedLink{a,b,au,bu,oa,ob,ir}: ir

type ViewElem<+n: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -f: Index.At(n), -q: Index.At(n)> is Data:
  ViewElem{
    +val: U,
    +in_view: View<n,U,s,f,q,val>
  }

def view_elem_val(+n: Nat, -U: Data, -s: Structural.Configuration<n,U>,
    -f: Index.At(n), -q: Index.At(n), e: ViewElem<n,U,s,f,q>) -> U:
  match e:
    case ViewElem{val,iv}: val

def view_vertex(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n)) -> Vertex.Code<U>:
  Vertex.Code{ViewElem<n,U,s,f,q>,Fn.Code{view_elem_val(n,U,s,f,q)}}

def view_carrier_val(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n),
    x: Vertex.Carrier(U,view_vertex(n,U,s,f,q))) -> U:
  view_elem_val(n,U,s,f,q,Vertex.unbox(ViewElem<n,U,s,f,q>,x))

def view_carrier_head(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n),
    x: Vertex.Carrier(U,view_vertex(n,U,s,f,q))) -> Vertex.Carrier(U,Structural.head_at(n,U,s,f)):
  match x:
    case Vertex.Box{ViewElem{val,View{Structural.Member{elem,owned},par,hc,hq}}}: elem

def view_carrier_owned(+n: Nat, -U: Data, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n),
    +x: Vertex.Carrier(U,view_vertex(n,U,s,f,q))) ->
    Interpret.CarrierOwned(U,Structural.head_at(n,U,s,f),
      view_carrier_head(n,U,s,f,q,x),view_carrier_val(n,U,s,f,q,x)):
  match x:
    case Vertex.Box{ViewElem{val,View{Structural.Member{elem,owned},par,hc,hq}}}:
      Interpret.owned_from_ambient(U,Structural.head_at(n,U,s,f),elem,val,owned)

type HeadViewLink<+n: Nat, -U: Data, -m: Core.Core<n>, -s: Structural.Configuration<n,U>,
    -f: Index.At(n), -q: Index.At(n)> is Data:
  HeadViewLink{
    +orig: Interpret.RestrictedLink<U,
      Structural.head_at(n,U,s,Interpret.parent_or_self(n,Core.eff(n,m),f)),
      Structural.head_at(n,U,s,f),
      Structural.contains_at(n,U,s,f)>,
    +src_q: Vertex.Carrier(U,Structural.head_at(n,U,s,q)),
    +src_q_owned: Interpret.CarrierOwned(U,Structural.head_at(n,U,s,q),src_q,
      rlink_au(U,
        Structural.head_at(n,U,s,Interpret.parent_or_self(n,Core.eff(n,m),f)),
        Structural.head_at(n,U,s,f),
        Structural.contains_at(n,U,s,f),orig)),
    +dst_v: Vertex.Carrier(U,view_vertex(n,U,s,f,q)),
    +dst_eq: {view_carrier_head(n,U,s,f,q,dst_v) ==
      Interpret.rlink_right(U,
        Structural.head_at(n,U,s,Interpret.parent_or_self(n,Core.eff(n,m),f)),
        Structural.head_at(n,U,s,f),
        Structural.contains_at(n,U,s,f),orig) :
      Vertex.Carrier(U,Structural.head_at(n,U,s,f))}
  }

type DerefViewLink<+n: Nat, -U: Data, -m: Core.Core<n>, -s: Structural.Configuration<n,U>,
    -f: Index.At(n), -q: Index.At(n)> is Data:
  DerefViewLink{
    +orig: Interpret.RestrictedLink<U,
      Structural.head_at(n,U,s,f),
      Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f)),
      Structural.deref_at(n,U,s,f)>,
    +src_v: Vertex.Carrier(U,view_vertex(n,U,s,f,q)),
    +src_eq: {view_carrier_head(n,U,s,f,q,src_v) ==
      Interpret.rlink_left(U,
        Structural.head_at(n,U,s,f),
        Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f)),
        Structural.deref_at(n,U,s,f),orig) :
      Vertex.Carrier(U,Structural.head_at(n,U,s,f))}
  }

def head_view_link(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n), l: HeadViewLink<n,U,m,s,f,q>) ->
    Interpret.RestrictedLink<U,
      Structural.head_at(n,U,s,Interpret.parent_or_self(n,Core.eff(n,m),f)),
      Structural.head_at(n,U,s,f),
      Structural.contains_at(n,U,s,f)>:
  match l:
    case HeadViewLink{orig,sq,sqo,dv,de}: orig

def head_view_src(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n), l: HeadViewLink<n,U,m,s,f,q>) ->
    Vertex.Carrier(U,Structural.head_at(n,U,s,q)):
  match l:
    case HeadViewLink{orig,sq,sqo,dv,de}: sq

def head_view_dst(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n), l: HeadViewLink<n,U,m,s,f,q>) ->
    Vertex.Carrier(U,view_vertex(n,U,s,f,q)):
  match l:
    case HeadViewLink{orig,sq,sqo,dv,de}: dv

def head_view_dst_eq(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n), +l: HeadViewLink<n,U,m,s,f,q>) ->
    {view_carrier_head(n,U,s,f,q,head_view_dst(n,U,m,s,f,q,l)) ==
     Interpret.rlink_right(U,
       Structural.head_at(n,U,s,Interpret.parent_or_self(n,Core.eff(n,m),f)),
       Structural.head_at(n,U,s,f),
       Structural.contains_at(n,U,s,f),head_view_link(n,U,m,s,f,q,l)) :
     Vertex.Carrier(U,Structural.head_at(n,U,s,f))}:
  match l:
    case HeadViewLink{orig,sq,sqo,dv,de}: de

def head_view_key_fn(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n), l: HeadViewLink<n,U,m,s,f,q>) ->
    Pair.LinkPair<
      Vertex.Carrier(U,Structural.head_at(n,U,s,Interpret.parent_or_self(n,Core.eff(n,m),f))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,f))>:
  Interpret.rlink_pair(U,
    Structural.head_at(n,U,s,Interpret.parent_or_self(n,Core.eff(n,m),f)),
    Structural.head_at(n,U,s,f),
    Structural.contains_at(n,U,s,f),head_view_link(n,U,m,s,f,q,l))

def deref_view_link(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n), l: DerefViewLink<n,U,m,s,f,q>) ->
    Interpret.RestrictedLink<U,
      Structural.head_at(n,U,s,f),
      Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f)),
      Structural.deref_at(n,U,s,f)>:
  match l:
    case DerefViewLink{orig,sv,se}: orig

def deref_view_src(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n), l: DerefViewLink<n,U,m,s,f,q>) ->
    Vertex.Carrier(U,view_vertex(n,U,s,f,q)):
  match l:
    case DerefViewLink{orig,sv,se}: sv

def deref_view_dst(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n), l: DerefViewLink<n,U,m,s,f,q>) ->
    Vertex.Carrier(U,Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f))):
  Interpret.rlink_right(U,
    Structural.head_at(n,U,s,f),
    Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f)),
    Structural.deref_at(n,U,s,f),deref_view_link(n,U,m,s,f,q,l))

def deref_view_src_eq(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n), +l: DerefViewLink<n,U,m,s,f,q>) ->
    {view_carrier_head(n,U,s,f,q,deref_view_src(n,U,m,s,f,q,l)) ==
     Interpret.rlink_left(U,
       Structural.head_at(n,U,s,f),
       Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f)),
       Structural.deref_at(n,U,s,f),deref_view_link(n,U,m,s,f,q,l)) :
     Vertex.Carrier(U,Structural.head_at(n,U,s,f))}:
  match l:
    case DerefViewLink{orig,sv,se}: se

def deref_view_key_fn(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n), l: DerefViewLink<n,U,m,s,f,q>) ->
    Pair.LinkPair<
      Vertex.Carrier(U,Structural.head_at(n,U,s,f)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f)))>:
  Interpret.rlink_pair(U,
    Structural.head_at(n,U,s,f),
    Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f)),
    Structural.deref_at(n,U,s,f),deref_view_link(n,U,m,s,f,q,l))

def head_view_span(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n)) ->
    Raw.Code<Vertex.Carrier(U,Structural.head_at(n,U,s,q)),
      Vertex.Carrier(U,view_vertex(n,U,s,f,q)),HeadViewLink<n,U,m,s,f,q>>:
  Raw.Code{Fn.Code{head_view_src(n,U,m,s,f,q)},Fn.Code{head_view_dst(n,U,m,s,f,q)}}

def head_view_key(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n)) ->
    Fn.Code<HeadViewLink<n,U,m,s,f,q>,
      Pair.LinkPair<
        Vertex.Carrier(U,Structural.head_at(n,U,s,Interpret.parent_or_self(n,Core.eff(n,m),f))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,f))>>:
  Fn.Code{head_view_key_fn(n,U,m,s,f,q)}

def deref_view_span(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n)) ->
    Raw.Code<Vertex.Carrier(U,view_vertex(n,U,s,f,q)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f))),
      DerefViewLink<n,U,m,s,f,q>>:
  Raw.Code{Fn.Code{deref_view_src(n,U,m,s,f,q)},Fn.Code{deref_view_dst(n,U,m,s,f,q)}}

def deref_view_key(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n)) ->
    Fn.Code<DerefViewLink<n,U,m,s,f,q>,
      Pair.LinkPair<
        Vertex.Carrier(U,Structural.head_at(n,U,s,f)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f)))>>:
  Fn.Code{deref_view_key_fn(n,U,m,s,f,q)}

def head_view_edge(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n)) ->
    Packet.Edge<U,Structural.head_at(n,U,s,q),view_vertex(n,U,s,f,q)>:
  Packet.Edge{
    HeadViewLink<n,U,m,s,f,q>,
    Pair.LinkPair<
      Vertex.Carrier(U,Structural.head_at(n,U,s,Interpret.parent_or_self(n,Core.eff(n,m),f))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,f))>,
    head_view_span(n,U,m,s,f,q),
    head_view_key(n,U,m,s,f,q)
  }

def parent_view_edge(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n)) ->
    Packet.Edge<U,view_vertex(n,U,s,f,q),Structural.head_at(n,U,s,q)>:
  Packet.Edge{
    HeadViewLink<n,U,m,s,f,q>,
    Pair.LinkPair<
      Vertex.Carrier(U,Structural.head_at(n,U,s,Interpret.parent_or_self(n,Core.eff(n,m),f))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,f))>,
    Raw.inverse(Vertex.Carrier(U,Structural.head_at(n,U,s,q)),
      Vertex.Carrier(U,view_vertex(n,U,s,f,q)),
      HeadViewLink<n,U,m,s,f,q>,head_view_span(n,U,m,s,f,q)),
    head_view_key(n,U,m,s,f,q)
  }

def deref_view_edge(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n)) ->
    Packet.Edge<U,view_vertex(n,U,s,f,q),
      Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f))>:
  Packet.Edge{
    DerefViewLink<n,U,m,s,f,q>,
    Pair.LinkPair<
      Vertex.Carrier(U,Structural.head_at(n,U,s,f)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f)))>,
    deref_view_span(n,U,m,s,f,q),
    deref_view_key(n,U,m,s,f,q)
  }

def target_view_edge(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n)) ->
    Packet.Edge<U,Structural.head_at(n,U,s,q),
      Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f))>:
  +vq: Vertex.Code<U> = Structural.head_at(n,U,s,q)
  +vv: Vertex.Code<U> = view_vertex(n,U,s,f,q)
  +vt: Vertex.Code<U> = Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f))
  +vp: Vertex.Code<U> = Structural.head_at(n,U,s,Interpret.parent_or_self(n,Core.eff(n,m),f))
  +vf: Vertex.Code<U> = Structural.head_at(n,U,s,f)
  Packet.Edge{
    Key.Pullback<Vertex.Carrier(U,vq),Vertex.Carrier(U,vv),Vertex.Carrier(U,vt),
      HeadViewLink<n,U,m,s,f,q>,DerefViewLink<n,U,m,s,f,q>,
      head_view_span(n,U,m,s,f,q),deref_view_span(n,U,m,s,f,q)>,
    Pair.LinkPair<
      Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vf)>,
      Pair.LinkPair<Vertex.Carrier(U,vf),Vertex.Carrier(U,vt)>>,
    Key.composition(Vertex.Carrier(U,vq),Vertex.Carrier(U,vv),Vertex.Carrier(U,vt),
      HeadViewLink<n,U,m,s,f,q>,DerefViewLink<n,U,m,s,f,q>,
      head_view_span(n,U,m,s,f,q),deref_view_span(n,U,m,s,f,q)),
    Key.pullback_key(Vertex.Carrier(U,vq),Vertex.Carrier(U,vv),Vertex.Carrier(U,vt),
      HeadViewLink<n,U,m,s,f,q>,DerefViewLink<n,U,m,s,f,q>,
      Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vf)>,
      Pair.LinkPair<Vertex.Carrier(U,vf),Vertex.Carrier(U,vt)>,
      head_view_span(n,U,m,s,f,q),deref_view_span(n,U,m,s,f,q),
      head_view_key(n,U,m,s,f,q),deref_view_key(n,U,m,s,f,q))
  }

# [impl->req~clafer-inherited-realization~1]
def head_view_arrow(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n)) -> Arrow.Code<U>:
  Packet.edge(U,Structural.head_at(n,U,s,q),view_vertex(n,U,s,f,q),head_view_edge(n,U,m,s,f,q))

# [impl->req~clafer-inherited-realization~1]
def parent_view_arrow(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n)) -> Arrow.Code<U>:
  Packet.edge(U,view_vertex(n,U,s,f,q),Structural.head_at(n,U,s,q),parent_view_edge(n,U,m,s,f,q))

# [impl->req~clafer-inherited-realization~1]
def deref_view_arrow(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n)) -> Arrow.Code<U>:
  Packet.edge(U,view_vertex(n,U,s,f,q),
    Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f)),
    deref_view_edge(n,U,m,s,f,q))

# [impl->req~clafer-inherited-realization~1]
def target_view_arrow(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n)) -> Arrow.Code<U>:
  Packet.edge(U,Structural.head_at(n,U,s,q),
    Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f)),
    target_view_edge(n,U,m,s,f,q))

def view_inverse_packet(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n)) -> Packet.Opposite<U>:
  Packet.Opposite{Structural.head_at(n,U,s,q),view_vertex(n,U,s,f,q),
    head_view_edge(n,U,m,s,f,q),parent_view_edge(n,U,m,s,f,q)}

def view_triangle_packet(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n)) -> Packet.Triangle<U>:
  Packet.Triangle{
    Structural.head_at(n,U,s,q),
    view_vertex(n,U,s,f,q),
    Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f)),
    head_view_edge(n,U,m,s,f,q),
    deref_view_edge(n,U,m,s,f,q),
    target_view_edge(n,U,m,s,f,q)
  }

# [proof->req~clafer-inherited-realization~1]
def view_inverse(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n)) ->
    Dispatch.inverse(U,view_inverse_packet(n,U,m,s,f,q)):
  +vq: Vertex.Code<U> = Structural.head_at(n,U,s,q)
  +vv: Vertex.Code<U> = view_vertex(n,U,s,f,q)
  +vp: Vertex.Code<U> = Structural.head_at(n,U,s,Interpret.parent_or_self(n,Core.eff(n,m),f))
  +vf: Vertex.Code<U> = Structural.head_at(n,U,s,f)
  Iso.refl(Vertex.Carrier(U,vv),Vertex.Carrier(U,vq),
    Vertex.Box<HeadViewLink<n,U,m,s,f,q>>,
    Vertex.Box<Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vf)>>,
    Arrow.wrap_span(Vertex.Carrier(U,vv),Vertex.Carrier(U,vq),
      HeadViewLink<n,U,m,s,f,q>,
      Raw.inverse(Vertex.Carrier(U,vq),Vertex.Carrier(U,vv),
        HeadViewLink<n,U,m,s,f,q>,head_view_span(n,U,m,s,f,q))),
    Arrow.wrap_key(HeadViewLink<n,U,m,s,f,q>,
      Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vf)>,
      head_view_key(n,U,m,s,f,q)))

# [proof->req~clafer-inherited-realization~1]
def view_commutes(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n)) ->
    Dispatch.commutation(U,view_triangle_packet(n,U,m,s,f,q)):
  +vq: Vertex.Code<U> = Structural.head_at(n,U,s,q)
  +vv: Vertex.Code<U> = view_vertex(n,U,s,f,q)
  +vt: Vertex.Code<U> = Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f))
  +vp: Vertex.Code<U> = Structural.head_at(n,U,s,Interpret.parent_or_self(n,Core.eff(n,m),f))
  +vf: Vertex.Code<U> = Structural.head_at(n,U,s,f)
  Interpret.wrap_pullback_iso_fn(
    Vertex.Carrier(U,vq),Vertex.Carrier(U,vv),Vertex.Carrier(U,vt),
    HeadViewLink<n,U,m,s,f,q>,DerefViewLink<n,U,m,s,f,q>,
    Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vf)>,
    Pair.LinkPair<Vertex.Carrier(U,vf),Vertex.Carrier(U,vt)>,
    head_view_span(n,U,m,s,f,q),deref_view_span(n,U,m,s,f,q),
    head_view_key(n,U,m,s,f,q),deref_view_key(n,U,m,s,f,q))

# Forgetting restriction proofs injects links into original head/deref/target spans (Q1).
# [proof->req~clafer-inherited-realization~1]
def head_links_injective(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n),
    +l1: HeadViewLink<n,U,m,s,f,q>, +l2: HeadViewLink<n,U,m,s,f,q>,
    same: Key.Same(
      Interpret.RestrictedLink<U,
        Structural.head_at(n,U,s,Interpret.parent_or_self(n,Core.eff(n,m),f)),
        Structural.head_at(n,U,s,f),Structural.contains_at(n,U,s,f)>,
      Pair.LinkPair<
        Vertex.Carrier(U,Structural.head_at(n,U,s,Interpret.parent_or_self(n,Core.eff(n,m),f))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,f))>,
      Interpret.rel_key(U,
        Structural.head_at(n,U,s,Interpret.parent_or_self(n,Core.eff(n,m),f)),
        Structural.head_at(n,U,s,f),Structural.contains_at(n,U,s,f)),
      head_view_link(n,U,m,s,f,q,l1),head_view_link(n,U,m,s,f,q,l2))) ->
    Key.Same(HeadViewLink<n,U,m,s,f,q>,
      Pair.LinkPair<
        Vertex.Carrier(U,Structural.head_at(n,U,s,Interpret.parent_or_self(n,Core.eff(n,m),f))),
        Vertex.Carrier(U,Structural.head_at(n,U,s,f))>,
      head_view_key(n,U,m,s,f,q),l1,l2):
  same

# [proof->req~clafer-inherited-realization~1]
def deref_links_injective(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n),
    +l1: DerefViewLink<n,U,m,s,f,q>, +l2: DerefViewLink<n,U,m,s,f,q>,
    same: Key.Same(
      Interpret.RestrictedLink<U,
        Structural.head_at(n,U,s,f),
        Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f)),
        Structural.deref_at(n,U,s,f)>,
      Pair.LinkPair<
        Vertex.Carrier(U,Structural.head_at(n,U,s,f)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f)))>,
      Interpret.rel_key(U,
        Structural.head_at(n,U,s,f),
        Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f)),
        Structural.deref_at(n,U,s,f)),
      deref_view_link(n,U,m,s,f,q,l1),deref_view_link(n,U,m,s,f,q,l2))) ->
    Key.Same(DerefViewLink<n,U,m,s,f,q>,
      Pair.LinkPair<
        Vertex.Carrier(U,Structural.head_at(n,U,s,f)),
        Vertex.Carrier(U,Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f)))>,
      deref_view_key(n,U,m,s,f,q),l1,l2):
  same

def TargetViewLink(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n)) -> Data:
  Key.Pullback<
    Vertex.Carrier(U,Structural.head_at(n,U,s,q)),
    Vertex.Carrier(U,view_vertex(n,U,s,f,q)),
    Vertex.Carrier(U,Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f))),
    HeadViewLink<n,U,m,s,f,q>,DerefViewLink<n,U,m,s,f,q>,
    head_view_span(n,U,m,s,f,q),deref_view_span(n,U,m,s,f,q)>

def TargetOrigLink(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n)) -> Data:
  +vp: Vertex.Code<U> = Structural.head_at(n,U,s,Interpret.parent_or_self(n,Core.eff(n,m),f))
  +vf: Vertex.Code<U> = Structural.head_at(n,U,s,f)
  +vt: Vertex.Code<U> = Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f))
  +rc: Vertex.Code<Pair.LinkPair<U,U>> = Structural.contains_at(n,U,s,f)
  +rd: Vertex.Code<Pair.LinkPair<U,U>> = Structural.deref_at(n,U,s,f)
  Key.Pullback<
    Vertex.Carrier(U,vp),Vertex.Carrier(U,vf),Vertex.Carrier(U,vt),
    Interpret.RestrictedLink<U,vp,vf,rc>,Interpret.RestrictedLink<U,vf,vt,rd>,
    Interpret.rel_span(U,vp,vf,rc),Interpret.rel_span(U,vf,vt,rd)>

def TargetKeyId(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n)) -> Data:
  Pair.LinkPair<
    Pair.LinkPair<
      Vertex.Carrier(U,Structural.head_at(n,U,s,Interpret.parent_or_self(n,Core.eff(n,m),f))),
      Vertex.Carrier(U,Structural.head_at(n,U,s,f))>,
    Pair.LinkPair<
      Vertex.Carrier(U,Structural.head_at(n,U,s,f)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f)))>>

def target_view_key(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n)) ->
    Fn.Code<TargetViewLink(n,U,m,s,f,q),TargetKeyId(n,U,m,s,f)>:
  +vq: Vertex.Code<U> = Structural.head_at(n,U,s,q)
  +vv: Vertex.Code<U> = view_vertex(n,U,s,f,q)
  +vt: Vertex.Code<U> = Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f))
  +vp: Vertex.Code<U> = Structural.head_at(n,U,s,Interpret.parent_or_self(n,Core.eff(n,m),f))
  +vf: Vertex.Code<U> = Structural.head_at(n,U,s,f)
  Key.pullback_key(
    Vertex.Carrier(U,vq),Vertex.Carrier(U,vv),Vertex.Carrier(U,vt),
    HeadViewLink<n,U,m,s,f,q>,DerefViewLink<n,U,m,s,f,q>,
    Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vf)>,
    Pair.LinkPair<Vertex.Carrier(U,vf),Vertex.Carrier(U,vt)>,
    head_view_span(n,U,m,s,f,q),deref_view_span(n,U,m,s,f,q),
    head_view_key(n,U,m,s,f,q),deref_view_key(n,U,m,s,f,q))

def target_orig_key(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n)) -> Fn.Code<TargetOrigLink(n,U,m,s,f),TargetKeyId(n,U,m,s,f)>:
  +vp: Vertex.Code<U> = Structural.head_at(n,U,s,Interpret.parent_or_self(n,Core.eff(n,m),f))
  +vf: Vertex.Code<U> = Structural.head_at(n,U,s,f)
  +vt: Vertex.Code<U> = Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f))
  +rc: Vertex.Code<Pair.LinkPair<U,U>> = Structural.contains_at(n,U,s,f)
  +rd: Vertex.Code<Pair.LinkPair<U,U>> = Structural.deref_at(n,U,s,f)
  Key.pullback_key(
    Vertex.Carrier(U,vp),Vertex.Carrier(U,vf),Vertex.Carrier(U,vt),
    Interpret.RestrictedLink<U,vp,vf,rc>,Interpret.RestrictedLink<U,vf,vt,rd>,
    Pair.LinkPair<Vertex.Carrier(U,vp),Vertex.Carrier(U,vf)>,
    Pair.LinkPair<Vertex.Carrier(U,vf),Vertex.Carrier(U,vt)>,
    Interpret.rel_span(U,vp,vf,rc),Interpret.rel_span(U,vf,vt,rd),
    Interpret.rel_key(U,vp,vf,rc),Interpret.rel_key(U,vf,vt,rd))

def target_view_link_pair(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n),
    +h: HeadViewLink<n,U,m,s,f,q>, +k: DerefViewLink<n,U,m,s,f,q>,
    +hm: {head_view_dst(n,U,m,s,f,q,h) == deref_view_src(n,U,m,s,f,q,k) :
      Vertex.Carrier(U,view_vertex(n,U,s,f,q))}) -> TargetOrigLink(n,U,m,s,f):
  +vv: Vertex.Code<U> = view_vertex(n,U,s,f,q)
  +vp: Vertex.Code<U> = Structural.head_at(n,U,s,Interpret.parent_or_self(n,Core.eff(n,m),f))
  +vf: Vertex.Code<U> = Structural.head_at(n,U,s,f)
  +vt: Vertex.Code<U> = Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f))
  +rc: Vertex.Code<Pair.LinkPair<U,U>> = Structural.contains_at(n,U,s,f)
  +rd: Vertex.Code<Pair.LinkPair<U,U>> = Structural.deref_at(n,U,s,f)
  +match_orig: {Interpret.rlink_right(U,vp,vf,rc,head_view_link(n,U,m,s,f,q,h)) ==
    Interpret.rlink_left(U,vf,vt,rd,deref_view_link(n,U,m,s,f,q,k)) : Vertex.Carrier(U,vf)} =
    Equal.trans(Vertex.Carrier(U,vf),
      Interpret.rlink_right(U,vp,vf,rc,head_view_link(n,U,m,s,f,q,h)),
      view_carrier_head(n,U,s,f,q,head_view_dst(n,U,m,s,f,q,h)),
      Interpret.rlink_left(U,vf,vt,rd,deref_view_link(n,U,m,s,f,q,k)),
      Equal.sym(Vertex.Carrier(U,vf),
        view_carrier_head(n,U,s,f,q,head_view_dst(n,U,m,s,f,q,h)),
        Interpret.rlink_right(U,vp,vf,rc,head_view_link(n,U,m,s,f,q,h)),
        head_view_dst_eq(n,U,m,s,f,q,h)),
      Equal.trans(Vertex.Carrier(U,vf),
        view_carrier_head(n,U,s,f,q,head_view_dst(n,U,m,s,f,q,h)),
        view_carrier_head(n,U,s,f,q,deref_view_src(n,U,m,s,f,q,k)),
        Interpret.rlink_left(U,vf,vt,rd,deref_view_link(n,U,m,s,f,q,k)),
        Equal.cong(Vertex.Carrier(U,vv),Vertex.Carrier(U,vf),view_carrier_head(n,U,s,f,q),
          head_view_dst(n,U,m,s,f,q,h),deref_view_src(n,U,m,s,f,q,k),hm),
        deref_view_src_eq(n,U,m,s,f,q,k)))
  Key.Pullback{head_view_link(n,U,m,s,f,q,h),deref_view_link(n,U,m,s,f,q,k),match_orig}

def target_view_link(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n), +p: TargetViewLink(n,U,m,s,f,q)) -> TargetOrigLink(n,U,m,s,f):
  +vq: Vertex.Code<U> = Structural.head_at(n,U,s,q)
  +vv: Vertex.Code<U> = view_vertex(n,U,s,f,q)
  +vt: Vertex.Code<U> = Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f))
  Interpret.with_pullback_data(
    Vertex.Carrier(U,vq),Vertex.Carrier(U,vv),Vertex.Carrier(U,vt),
    HeadViewLink<n,U,m,s,f,q>,DerefViewLink<n,U,m,s,f,q>,
    head_view_span(n,U,m,s,f,q),deref_view_span(n,U,m,s,f,q),
    z => TargetOrigLink(n,U,m,s,f),p,
    h => k => hm => target_view_link_pair(n,U,m,s,f,q,h,k,hm))

# [proof->req~clafer-inherited-realization~1]
def target_links_injective(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n),
    +p1: TargetViewLink(n,U,m,s,f,q), +p2: TargetViewLink(n,U,m,s,f,q),
    same: Key.Same(TargetOrigLink(n,U,m,s,f),TargetKeyId(n,U,m,s,f),
      target_orig_key(n,U,m,s,f),
      target_view_link(n,U,m,s,f,q,p1),target_view_link(n,U,m,s,f,q,p2))) ->
    Key.Same(TargetViewLink(n,U,m,s,f,q),TargetKeyId(n,U,m,s,f),
      target_view_key(n,U,m,s,f,q),p1,p2):
  +vq: Vertex.Code<U> = Structural.head_at(n,U,s,q)
  +vv: Vertex.Code<U> = view_vertex(n,U,s,f,q)
  +vt: Vertex.Code<U> = Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f))
  Interpret.with_pullback(
    Vertex.Carrier(U,vq),Vertex.Carrier(U,vv),Vertex.Carrier(U,vt),
    HeadViewLink<n,U,m,s,f,q>,DerefViewLink<n,U,m,s,f,q>,
    head_view_span(n,U,m,s,f,q),deref_view_span(n,U,m,s,f,q),
    z1 =>
      Key.Same(TargetOrigLink(n,U,m,s,f),TargetKeyId(n,U,m,s,f),
        target_orig_key(n,U,m,s,f),
        target_view_link(n,U,m,s,f,q,z1),target_view_link(n,U,m,s,f,q,p2)) ->
      Key.Same(TargetViewLink(n,U,m,s,f,q),TargetKeyId(n,U,m,s,f),
        target_view_key(n,U,m,s,f,q),z1,p2),
    p1,
    h1 => k1 => hm1 => same1 =>
      Interpret.with_pullback(
        Vertex.Carrier(U,vq),Vertex.Carrier(U,vv),Vertex.Carrier(U,vt),
        HeadViewLink<n,U,m,s,f,q>,DerefViewLink<n,U,m,s,f,q>,
        head_view_span(n,U,m,s,f,q),deref_view_span(n,U,m,s,f,q),
        z2 =>
          Key.Same(TargetOrigLink(n,U,m,s,f),TargetKeyId(n,U,m,s,f),
            target_orig_key(n,U,m,s,f),
            target_view_link(n,U,m,s,f,q,Key.Pullback{h1,k1,hm1}),target_view_link(n,U,m,s,f,q,z2)) ->
          Key.Same(TargetViewLink(n,U,m,s,f,q),TargetKeyId(n,U,m,s,f),
            target_view_key(n,U,m,s,f,q),Key.Pullback{h1,k1,hm1},z2),
        p2,
        h2 => k2 => hm2 => same2 => same2)(same1))(same)

# Reduction characterization for headView and derefView.
# [proof->req~clafer-inherited-realization~1]
def head_view_relation_to(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n),
    +p_c: Vertex.Carrier(U,Structural.head_at(n,U,s,q)), +pu: U,
    +op: Interpret.CarrierOwned(U,Structural.head_at(n,U,s,q),p_c,pu),
    +x_c: Vertex.Carrier(U,view_vertex(n,U,s,f,q)),
    red: Raw.Red(Vertex.Carrier(U,Structural.head_at(n,U,s,q)),
      Vertex.Carrier(U,view_vertex(n,U,s,f,q)),
      HeadViewLink<n,U,m,s,f,q>,head_view_span(n,U,m,s,f,q),p_c,x_c)) ->
    Structural.InContains(n,U,s,f,pu,view_carrier_val(n,U,s,f,q,x_c)):
  match red:
    case (HeadViewLink{orig,src_q,src_q_owned,dst_v,dst_eq},(hp,hx)):
      +vp: Vertex.Code<U> = Structural.head_at(n,U,s,Interpret.parent_or_self(n,Core.eff(n,m),f))
      +vf: Vertex.Code<U> = Structural.head_at(n,U,s,f)
      +vq: Vertex.Code<U> = Structural.head_at(n,U,s,q)
      +vv: Vertex.Code<U> = view_vertex(n,U,s,f,q)
      +rc: Vertex.Code<Pair.LinkPair<U,U>> = Structural.contains_at(n,U,s,f)
      +au: U = rlink_au(U,vp,vf,rc,orig)
      +bu: U = rlink_bu(U,vp,vf,rc,orig)
      +eau: {au == pu : U} = Interpret.owned_same_u(U,vq,src_q,p_c,au,pu,hp,src_q_owned,op)
      +eb_x: {Interpret.rlink_right(U,vp,vf,rc,orig) == view_carrier_head(n,U,s,f,q,x_c) : Vertex.Carrier(U,vf)} =
        Equal.trans(Vertex.Carrier(U,vf),
          Interpret.rlink_right(U,vp,vf,rc,orig),
          view_carrier_head(n,U,s,f,q,dst_v),
          view_carrier_head(n,U,s,f,q,x_c),
          Equal.sym(Vertex.Carrier(U,vf),view_carrier_head(n,U,s,f,q,dst_v),Interpret.rlink_right(U,vp,vf,rc,orig),dst_eq),
          Equal.cong(Vertex.Carrier(U,vv),Vertex.Carrier(U,vf),view_carrier_head(n,U,s,f,q),dst_v,x_c,hx))
      +ebu: {bu == view_carrier_val(n,U,s,f,q,x_c) : U} =
        Interpret.owned_same_u(U,vf,Interpret.rlink_right(U,vp,vf,rc,orig),view_carrier_head(n,U,s,f,q,x_c),
          bu,view_carrier_val(n,U,s,f,q,x_c),eb_x,rlink_ob(U,vp,vf,rc,orig),view_carrier_owned(n,U,s,f,q,x_c))
      cast_contains_u(n,U,s,f,au,pu,bu,view_carrier_val(n,U,s,f,q,x_c),eau,ebu,rlink_ir(U,vp,vf,rc,orig))

def head_view_rel_of_mem(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n),
    +p_c: Vertex.Carrier(U,Structural.head_at(n,U,s,q)), +pu: U,
    +op: Interpret.CarrierOwned(U,Structural.head_at(n,U,s,q),p_c,pu),
    +x_c: Vertex.Carrier(U,view_vertex(n,U,s,f,q)),
    +hcont: Structural.InContains(n,U,s,f,pu,view_carrier_val(n,U,s,f,q,x_c)),
    hp_pos: Structural.InHead(n,U,s,Interpret.parent_or_self(n,Core.eff(n,m),f),pu)) ->
    Raw.Red(Vertex.Carrier(U,Structural.head_at(n,U,s,q)),
      Vertex.Carrier(U,view_vertex(n,U,s,f,q)),
      HeadViewLink<n,U,m,s,f,q>,head_view_span(n,U,m,s,f,q),p_c,x_c):
  match hp_pos:
    case Structural.Member{a,oa}:
      +pos: Index.At(n) = Interpret.parent_or_self(n,Core.eff(n,m),f)
      +orig: Interpret.RestrictedLink<U,
        Structural.head_at(n,U,s,pos),Structural.head_at(n,U,s,f),Structural.contains_at(n,U,s,f)> =
        Interpret.RestrictedLink{
          a,view_carrier_head(n,U,s,f,q,x_c),pu,view_carrier_val(n,U,s,f,q,x_c),
          Interpret.owned_from_ambient(U,Structural.head_at(n,U,s,pos),a,pu,oa),
          view_carrier_owned(n,U,s,f,q,x_c),hcont
        }
      (HeadViewLink{orig,p_c,op,x_c,{==}},({==},{==}))

def head_view_rel_of_c_go(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n),
    +p_c: Vertex.Carrier(U,Structural.head_at(n,U,s,q)), +pu: U,
    +op: Interpret.CarrierOwned(U,Structural.head_at(n,U,s,q),p_c,pu),
    +x_c: Vertex.Carrier(U,view_vertex(n,U,s,f,q)),
    +hcont: Structural.InContains(n,U,s,f,pu,view_carrier_val(n,U,s,f,q,x_c)),
    +c: Index.At(n), +hc: {EffCore.row_parent(n,Core.eff(n,m),f) == Some{c} : Maybe<&2,Index.At(n)>},
    hpc: Structural.InHead(n,U,s,c,pu)) ->
    Raw.Red(Vertex.Carrier(U,Structural.head_at(n,U,s,q)),
      Vertex.Carrier(U,view_vertex(n,U,s,f,q)),
      HeadViewLink<n,U,m,s,f,q>,head_view_span(n,U,m,s,f,q),p_c,x_c):
  +pos: Index.At(n) = Interpret.parent_or_self(n,Core.eff(n,m),f)
  +hcp: {c == pos : Index.At(n)} =
    Equal.sym(Index.At(n),pos,c,Interpret.parent_or_self_eq(n,Core.eff(n,m),f,c,hc))
  head_view_rel_of_mem(n,U,m,s,f,q,p_c,pu,op,x_c,hcont,
    Structural.cast_in_head_decl(n,U,s,c,pos,pu,hcp,hpc))

def head_view_rel_of_ct(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n),
    +p_c: Vertex.Carrier(U,Structural.head_at(n,U,s,q)), +pu: U,
    +op: Interpret.CarrierOwned(U,Structural.head_at(n,U,s,q),p_c,pu),
    +x_c: Vertex.Carrier(U,view_vertex(n,U,s,f,q)),
    +hcont: Structural.InContains(n,U,s,f,pu,view_carrier_val(n,U,s,f,q,x_c)),
    tres: Structural.InHead(n,U,s,f,view_carrier_val(n,U,s,f,q,x_c)) &
      (&c: Index.At(n) -> ({EffCore.row_parent(n,Core.eff(n,m),f) == Some{c} : Maybe<&2,Index.At(n)>} & Structural.InHead(n,U,s,c,pu)))) ->
    Raw.Red(Vertex.Carrier(U,Structural.head_at(n,U,s,q)),
      Vertex.Carrier(U,view_vertex(n,U,s,f,q)),
      HeadViewLink<n,U,m,s,f,q>,head_view_span(n,U,m,s,f,q),p_c,x_c):
  match tres:
    case (hx,(c,(hc,hpc))):
      head_view_rel_of_c_go(n,U,m,s,f,q,p_c,pu,op,x_c,hcont,c,hc,hpc)

# [proof->req~clafer-inherited-realization~1]
def head_view_relation_of(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    typed: Structural.Typed(n,U,Core.eff(n,m),s),
    +f: Index.At(n), +q: Index.At(n),
    +p_c: Vertex.Carrier(U,Structural.head_at(n,U,s,q)), +pu: U,
    +op: Interpret.CarrierOwned(U,Structural.head_at(n,U,s,q),p_c,pu),
    +x_c: Vertex.Carrier(U,view_vertex(n,U,s,f,q)),
    +hcont: Structural.InContains(n,U,s,f,pu,view_carrier_val(n,U,s,f,q,x_c))) ->
    Raw.Red(Vertex.Carrier(U,Structural.head_at(n,U,s,q)),
      Vertex.Carrier(U,view_vertex(n,U,s,f,q)),
      HeadViewLink<n,U,m,s,f,q>,head_view_span(n,U,m,s,f,q),p_c,x_c):
  match typed:
    case (ct,dt):
      head_view_rel_of_ct(n,U,m,s,f,q,p_c,pu,op,x_c,hcont,ct(f,pu,view_carrier_val(n,U,s,f,q,x_c),hcont))

# [proof->req~clafer-inherited-realization~1]
def deref_view_relation_to(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n),
    +x_c: Vertex.Carrier(U,view_vertex(n,U,s,f,q)),
    +t_c: Vertex.Carrier(U,Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f))), +tu: U,
    +ot: Interpret.CarrierOwned(U,Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f)),t_c,tu),
    red: Raw.Red(Vertex.Carrier(U,view_vertex(n,U,s,f,q)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f))),
      DerefViewLink<n,U,m,s,f,q>,deref_view_span(n,U,m,s,f,q),x_c,t_c)) ->
    Structural.InDeref(n,U,s,f,view_carrier_val(n,U,s,f,q,x_c),tu):
  match red:
    case (DerefViewLink{orig,src_v,src_eq},(hx,ht)):
      +vf: Vertex.Code<U> = Structural.head_at(n,U,s,f)
      +vt: Vertex.Code<U> = Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f))
      +vv: Vertex.Code<U> = view_vertex(n,U,s,f,q)
      +rd: Vertex.Code<Pair.LinkPair<U,U>> = Structural.deref_at(n,U,s,f)
      +au: U = rlink_au(U,vf,vt,rd,orig)
      +bu: U = rlink_bu(U,vf,vt,rd,orig)
      +ea_x: {Interpret.rlink_left(U,vf,vt,rd,orig) == view_carrier_head(n,U,s,f,q,x_c) : Vertex.Carrier(U,vf)} =
        Equal.trans(Vertex.Carrier(U,vf),
          Interpret.rlink_left(U,vf,vt,rd,orig),
          view_carrier_head(n,U,s,f,q,src_v),
          view_carrier_head(n,U,s,f,q,x_c),
          Equal.sym(Vertex.Carrier(U,vf),view_carrier_head(n,U,s,f,q,src_v),Interpret.rlink_left(U,vf,vt,rd,orig),src_eq),
          Equal.cong(Vertex.Carrier(U,vv),Vertex.Carrier(U,vf),view_carrier_head(n,U,s,f,q),src_v,x_c,hx))
      +eau: {au == view_carrier_val(n,U,s,f,q,x_c) : U} =
        Interpret.owned_same_u(U,vf,Interpret.rlink_left(U,vf,vt,rd,orig),view_carrier_head(n,U,s,f,q,x_c),
          au,view_carrier_val(n,U,s,f,q,x_c),ea_x,rlink_oa(U,vf,vt,rd,orig),view_carrier_owned(n,U,s,f,q,x_c))
      +ebu: {bu == tu : U} =
        Interpret.owned_same_u(U,vt,Interpret.rlink_right(U,vf,vt,rd,orig),t_c,bu,tu,ht,rlink_ob(U,vf,vt,rd,orig),ot)
      cast_deref_u(n,U,s,f,au,view_carrier_val(n,U,s,f,q,x_c),bu,tu,eau,ebu,rlink_ir(U,vf,vt,rd,orig))

# [proof->req~clafer-inherited-realization~1]
def deref_view_relation_of(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +f: Index.At(n), +q: Index.At(n),
    +x_c: Vertex.Carrier(U,view_vertex(n,U,s,f,q)),
    +t_c: Vertex.Carrier(U,Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f))), +tu: U,
    +ot: Interpret.CarrierOwned(U,Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f)),t_c,tu),
    +hderef: Structural.InDeref(n,U,s,f,view_carrier_val(n,U,s,f,q,x_c),tu)) ->
    Raw.Red(Vertex.Carrier(U,view_vertex(n,U,s,f,q)),
      Vertex.Carrier(U,Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f))),
      DerefViewLink<n,U,m,s,f,q>,deref_view_span(n,U,m,s,f,q),x_c,t_c):
  +orig: Interpret.RestrictedLink<U,
    Structural.head_at(n,U,s,f),
    Structural.head_at(n,U,s,Interpret.target_or_self(n,Core.eff(n,m),f)),
    Structural.deref_at(n,U,s,f)> =
    Interpret.RestrictedLink{
      view_carrier_head(n,U,s,f,q,x_c),t_c,view_carrier_val(n,U,s,f,q,x_c),tu,
      view_carrier_owned(n,U,s,f,q,x_c),ot,hderef
    }
  (DerefViewLink{orig,x_c,{==}},({==},{==}))
