import Base
import ../structural_semantics/Core.bend as EffCore
import ../structural_semantics/Structural.bend as Structural
import ../structural_semantics/Bridge.bend as Bridge
import ../compile_groups/Support.bend as GroupSupport
import ../compile_structure/Lookup.bend as Lookup
import ../compile_structure/DecideWF.bend as DecideWF
import ../syntax/Data.bend as Syntax
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../mcs_family/Reference.bend as FamilyRef
import ../mcs_family/Family.bend as Family
import ../../DPGraph/coverage/Meaning.bend as Coverage
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/signature/Index.bend as Index

# SoSyM §5.3.4–5, §5.5 and Appendix 6 (D2/D4/D6): selected inherited
# realization core, explicit abstract provenance, structural satisfaction,
# abstract coverage correspondence, ancestry monotonicity, and reachability.

# [impl->req~clafer-inherited-realization~1]
type Core<+n: Nat> is Data:
  Core{
    +eff: EffCore.Core<n>,
    +explicit_abstract: Finite.Vec(Bool,n)
  }

def eff(+n: Nat, m: Core<n>) -> EffCore.Core<n>:
  match m:
    case Core{e,ea}: e

def explicit_abstract(+n: Nat, m: Core<n>) -> Finite.Vec(Bool,n):
  match m:
    case Core{e,ea}: ea

def explicit_abstract_at(+n: Nat, +m: Core<n>, +d: Index.At(n)) -> Bool:
  Finite.get(Bool,n,explicit_abstract(n,m),d)

# AST projection preserving authored explicit abstractness alongside erasure.
def explicit_abstract_vec(+ast: Traversal.AST, +k: Nat, +cs: Finite.Vec(Occurrence.At(ast),k)) ->
    Finite.Vec(Bool,k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case Finite.Cell{c,rest}:
          Finite.Cell{Syntax.authored_abstract(Occurrence.declaration(ast,c)),explicit_abstract_vec(ast,p,rest)}

def get_explicit_abstract_vec(+ast: Traversal.AST, +k: Nat, +cs: Finite.Vec(Occurrence.At(ast),k),
    +i: Index.At(k)) ->
    {Finite.get(Bool,k,explicit_abstract_vec(ast,k,cs),i) ==
      Syntax.authored_abstract(Occurrence.declaration(ast,Finite.get(Occurrence.At(ast),k,cs,i))) : Bool}:
  match k:
    case 0n:
      Index.absurd({Finite.get(Bool,0n,explicit_abstract_vec(ast,0n,cs),i) ==
        Syntax.authored_abstract(Occurrence.declaration(ast,Finite.get(Occurrence.At(ast),0n,cs,i))) : Bool},i)
    case 1n+p:
      match cs:
        case Finite.Cell{c,rest}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_explicit_abstract_vec(ast,p,rest,j)

# [impl->req~clafer-inherited-realization~1]
def of_ast(+ast: Traversal.AST, +rf: Occurrence.At(ast)) -> Core<EffCore.entry_count(ast)>:
  +n: Nat = EffCore.entry_count(ast)
  Core{
    EffCore.erase_code(ast,rf),
    explicit_abstract_vec(ast,n,EffCore.indices_vec(n))
  }

# [proof->req~clafer-inherited-realization~1]
def forget_ast(+ast: Traversal.AST, +rf: Occurrence.At(ast)) ->
    {eff(EffCore.entry_count(ast),of_ast(ast,rf)) == EffCore.erase_code(ast,rf) :
      EffCore.Core<EffCore.entry_count(ast)>}:
  {==}

# [proof->req~clafer-inherited-realization~1]
def explicit_abstract_of_ast_at(+ast: Traversal.AST, +rf: Occurrence.At(ast), +c: Occurrence.At(ast)) ->
    {explicit_abstract_at(EffCore.entry_count(ast),of_ast(ast,rf),c) ==
      Syntax.authored_abstract(Occurrence.declaration(ast,c)) : Bool}:
  +n: Nat = EffCore.entry_count(ast)
  +ivs: Finite.Vec(Occurrence.At(ast),n) = EffCore.indices_vec(n)
  Equal.trans(Bool,
    Finite.get(Bool,n,explicit_abstract_vec(ast,n,ivs),c),
    Syntax.authored_abstract(Occurrence.declaration(ast,Finite.get(Occurrence.At(ast),n,ivs,c))),
    Syntax.authored_abstract(Occurrence.declaration(ast,c)),
    get_explicit_abstract_vec(ast,n,ivs,c),
    Equal.cong(Occurrence.At(ast),Bool,x => Syntax.authored_abstract(Occurrence.declaration(ast,x)),
      Finite.get(Occurrence.At(ast),n,ivs,c),c,EffCore.get_indices_vec(n,c)))

# Selected Appendix 6 realization discipline (Clafer.Semantics.Realization.Core.Selected).
# [impl->req~clafer-inherited-realization~1]
def Selected(+n: Nat, +m: Core<n>) -> Type:
  (@+d: Index.At(n) -> {explicit_abstract_at(n,m,d) == True{} : Bool} ->
    ({EffCore.row_abstract(n,eff(n,m),d) == True{} : Bool} &
     {EffCore.row_parent(n,eff(n,m),d) == None{} : Maybe<&2,Index.At(n)>})) &
  ((@+d: Index.At(n) ->
    {EffCore.row_parent(n,eff(n,m),d) == None{} : Maybe<&2,Index.At(n)>} ->
    {EffCore.row_abstract(n,eff(n,m),d) == True{} : Bool} ->
    {explicit_abstract_at(n,m,d) == True{} : Bool}) &
   ((@+d: Index.At(n) -> @+c: Index.At(n) ->
     {EffCore.row_super(n,eff(n,m),d) == Some{c} : Maybe<&2,Index.At(n)>} ->
     ({explicit_abstract_at(n,m,c) == True{} : Bool} &
      {EffCore.row_ref(n,eff(n,m),c) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(n)>})) &
    ((@+d: Index.At(n) -> @+t: Index.At(n) ->
      {EffCore.row_target(n,eff(n,m),d) == Some{t} : Maybe<&2,Index.At(n)>} ->
      {FamilyRef.present(Index.At(n),EffCore.row_parent(n,eff(n,m),d)) == True{} : Bool}) &
     (&rank: Finite.Vec(Nat,n) ->
      ((@+d: Index.At(n) -> @+c: Index.At(n) ->
        {explicit_abstract_at(n,m,d) == True{} : Bool} ->
        {EffCore.row_super(n,eff(n,m),c) == Some{d} : Maybe<&2,Index.At(n)>} ->
        Order.LE(1n+Finite.get(Nat,n,rank,c),Finite.get(Nat,n,rank,d))) &
       (@+d: Index.At(n) -> @+p: Index.At(n) ->
        {explicit_abstract_at(n,m,d) == False{} : Bool} ->
        {EffCore.row_parent(n,eff(n,m),d) == Some{p} : Maybe<&2,Index.At(n)>} ->
        Order.LE(1n+Finite.get(Nat,n,rank,p),Finite.get(Nat,n,rank,d))))))))

# Explicit subtype coverage and ordinary-field group retention.
# [impl->req~clafer-inherited-realization~1]
def Abstracts(+n: Nat, -U: Data, +m: Core<n>, +s: Structural.Configuration<n,U>) -> Type:
  @+d: Index.At(n) -> {explicit_abstract_at(n,m,d) == True{} : Bool} ->
    (Structural.AbstractCoverAt(n,U,eff(n,m),s,d) &
     Structural.AbstractDisjointAt(n,U,eff(n,m),s,d))

# [impl->req~clafer-inherited-realization~1]
def Groups(+n: Nat, -U: Data, +m: Core<n>, +s: Structural.Configuration<n,U>) -> Type:
  @+d: Index.At(n) -> {explicit_abstract_at(n,m,d) == False{} : Bool} ->
    GroupSupport.Holds(n,U,EffCore.core_family(n,eff(n,m)),s,d)

# [impl->req~clafer-inherited-realization~1]
type Satisfies<+n: Nat, -U: Data, +m: Core<n>, +s: Structural.Configuration<n,U>> is Type:
  Satisfies{
    typed: Structural.Typed(n,U,eff(n,m),s),
    rooted: Structural.Rooted(n,U,eff(n,m),s),
    local: Bridge.LocalConditions(n,U,eff(n,m),s),
    abstracts: Abstracts(n,U,m,s),
    groups: Groups(n,U,m,s),
    disjoint: Structural.DeclarationDisjoint(n,U,eff(n,m),s)
  }

def AbstractGenericAt(+n: Nat, -U: Data, +m: Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n)) -> Type:
  (@+x: U -> Structural.InHead(n,U,s,d,x) ->
    Coverage.At(Index.At(n),U,
      c => Structural.SubtypeHead<n,U,eff(n,m),s,d,c>,
      c => Structural.SubtypeHead<n,U,eff(n,m),s,d,c>,
      c => U,
      Structural.abstract_fan(n,U,eff(n,m),s,d),x)) &
  Coverage.Disjoint(Index.At(n),U,
    c => Structural.SubtypeHead<n,U,eff(n,m),s,d,c>,
    c => Structural.SubtypeHead<n,U,eff(n,m),s,d,c>,
    c => U,
    Structural.abstract_fan(n,U,eff(n,m),s,d))

def AbstractsGeneric(+n: Nat, -U: Data, +m: Core<n>, +s: Structural.Configuration<n,U>) -> Type:
  @+d: Index.At(n) -> {explicit_abstract_at(n,m,d) == True{} : Bool} ->
    AbstractGenericAt(n,U,m,s,d)

def abstracts_generic_to_at(+n: Nat, -U: Data, +m: Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    pair: Structural.AbstractCoverAt(n,U,eff(n,m),s,d) & Structural.AbstractDisjointAt(n,U,eff(n,m),s,d)) ->
    AbstractGenericAt(n,U,m,s,d):
  match pair:
    case (cov,disj):
      (x => hx => Structural.abstract_cover_to(n,U,eff(n,m),s,d,cov,x,hx),
       Structural.abstract_disjoint_to(n,U,eff(n,m),s,d,disj))

# [proof->req~clafer-inherited-realization~1]
def abstracts_generic_to(+n: Nat, -U: Data, +m: Core<n>, +s: Structural.Configuration<n,U>,
    abs: Abstracts(n,U,m,s)) -> AbstractsGeneric(n,U,m,s):
  d => hd => abstracts_generic_to_at(n,U,m,s,d,abs(d,hd))

def abstracts_generic_of_at(+n: Nat, -U: Data, +m: Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), pair: AbstractGenericAt(n,U,m,s,d)) ->
    (Structural.AbstractCoverAt(n,U,eff(n,m),s,d) & Structural.AbstractDisjointAt(n,U,eff(n,m),s,d)):
  match pair:
    case (cov,disj):
      (Structural.abstract_cover_of(n,U,eff(n,m),s,d,cov),
       Structural.abstract_disjoint_of(n,U,eff(n,m),s,d,disj))

# [proof->req~clafer-inherited-realization~1]
def abstracts_generic_of(+n: Nat, -U: Data, +m: Core<n>, +s: Structural.Configuration<n,U>,
    gen: AbstractsGeneric(n,U,m,s)) -> Abstracts(n,U,m,s):
  d => hd => abstracts_generic_of_at(n,U,m,s,d,gen(d,hd))

def explicit_leaf_use(+n: Nat, -U: Data, +m: Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    leaf: @+c: Index.At(n) -> {EffCore.row_super(n,eff(n,m),c) == Some{d} : Maybe<&2,Index.At(n)>} -> Empty,
    +x: U,
    wit: &c: Index.At(n) ->
      ({EffCore.row_super(n,eff(n,m),c) == Some{d} : Maybe<&2,Index.At(n)>} & Structural.InHead(n,U,s,c,x))) -> Empty:
  match wit:
    case (+c,(hc,hcx)): leaf(c,hc)

def explicit_leaf_pair(+n: Nat, -U: Data, +m: Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    leaf: @+c: Index.At(n) -> {EffCore.row_super(n,eff(n,m),c) == Some{d} : Maybe<&2,Index.At(n)>} -> Empty,
    +x: U, hx: Structural.InHead(n,U,s,d,x),
    pair: Structural.AbstractCoverAt(n,U,eff(n,m),s,d) & Structural.AbstractDisjointAt(n,U,eff(n,m),s,d)) -> Empty:
  match pair:
    case (cov,disj): explicit_leaf_use(n,U,m,s,d,leaf,x,cov(x,hx))

# [proof->req~clafer-inherited-realization~1]
def explicit_leaf_empty(+n: Nat, -U: Data, +m: Core<n>, +s: Structural.Configuration<n,U>,
    abs: Abstracts(n,U,m,s), +d: Index.At(n),
    +hd: {explicit_abstract_at(n,m,d) == True{} : Bool},
    leaf: @+c: Index.At(n) -> {EffCore.row_super(n,eff(n,m),c) == Some{d} : Maybe<&2,Index.At(n)>} -> Empty,
    +x: U, hx: Structural.InHead(n,U,s,d,x)) -> Empty:
  explicit_leaf_pair(n,U,m,s,d,leaf,x,hx,abs(d,hd))

# Ancestor monotonicity along GroupSupport.Ancestor (polymorphic over +fam per Rule 2).
def FamInherits(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>, +s: Structural.Configuration<n,U>) -> Type:
  @+a: Index.At(n) -> @+b: Index.At(n) ->
    Family.SuperAt(Index.At(n),fam,a,Some{b}) ->
    @+x: U -> Structural.InHead(n,U,s,a,x) -> Structural.InHead(n,U,s,b,x)

def chain_steps(-C: Data, -fam: Family.Code<C>, ch: GroupSupport.SuperChain<C,fam>) -> Nat:
  match ch:
    case GroupSupport.ChainEnd{node}: 0n
    case GroupSupport.ChainTail{prev,nxt,edge}: 1n+chain_steps(C,fam,prev)

def ancestor_steps_gen(-C: Data, -fam: Family.Code<C>, -q: C, -p: C,
    anc: GroupSupport.Ancestor<C,fam,q,p>) -> Nat:
  match anc:
    case GroupSupport.Ancestor{ch,hs,he}: chain_steps(C,fam,ch)

def ancestor_steps(+n: Nat, +m: Core<n>, -q: Index.At(n), -p: Index.At(n),
    anc: GroupSupport.Ancestor<Index.At(n),EffCore.core_family(n,eff(n,m)),q,p>) -> Nat:
  ancestor_steps_gen(Index.At(n),EffCore.core_family(n,eff(n,m)),q,p,anc)

def chain_subset_gen(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>, +s: Structural.Configuration<n,U>,
    +ch: GroupSupport.SuperChain<Index.At(n),fam>,
    inhs: Structural.Copies(chain_steps(Index.At(n),fam,ch),FamInherits(n,U,fam,s)),
    +x: U,
    hx: Structural.InHead(n,U,s,GroupSupport.chain_start(Index.At(n),fam,ch),x)) ->
    Structural.InHead(n,U,s,GroupSupport.chain_end(Index.At(n),fam,ch),x):
  match ch:
    case GroupSupport.ChainEnd{node}: hx
    case GroupSupport.ChainTail{prev,nxt,edge}:
      match inhs:
        case (inh,rest):
          inh(GroupSupport.chain_end(Index.At(n),fam,prev),nxt,edge,x,
            chain_subset_gen(n,U,fam,s,prev,rest,x,hx))

def ancestor_subset_gen(+n: Nat, -U: Data, +fam: Family.Code<Index.At(n)>, +s: Structural.Configuration<n,U>,
    +q: Index.At(n), +p: Index.At(n),
    +path: GroupSupport.Ancestor<Index.At(n),fam,q,p>,
    inhs: Structural.Copies(ancestor_steps_gen(Index.At(n),fam,q,p,path),FamInherits(n,U,fam,s)),
    +x: U, hx: Structural.InHead(n,U,s,q,x)) -> Structural.InHead(n,U,s,p,x):
  match path:
    case GroupSupport.Ancestor{ch,hs,he}:
      +ch: GroupSupport.SuperChain<Index.At(n),fam> = ch
      Structural.cast_in_head_decl(n,U,s,GroupSupport.chain_end(Index.At(n),fam,ch),p,x,he,
        chain_subset_gen(n,U,fam,s,ch,inhs,x,
          Structural.cast_in_head_decl(n,U,s,q,GroupSupport.chain_start(Index.At(n),fam,ch),x,
            Equal.sym(Index.At(n),GroupSupport.chain_start(Index.At(n),fam,ch),q,hs),hx)))

# [proof->req~clafer-inherited-realization~1]
def ancestor_subset(+n: Nat, -U: Data, +m: Core<n>, +s: Structural.Configuration<n,U>,
    +q: Index.At(n), +p: Index.At(n),
    +path: GroupSupport.Ancestor<Index.At(n),EffCore.core_family(n,eff(n,m)),q,p>,
    inhs: Structural.Copies(ancestor_steps(n,m,q,p,path),Structural.Inherits(n,U,eff(n,m),s)),
    +x: U, hx: Structural.InHead(n,U,s,q,x)) -> Structural.InHead(n,U,s,p,x):
  ancestor_subset_gen(n,U,EffCore.core_family(n,eff(n,m)),s,q,p,path,inhs,x,hx)

# Decidable finite rank-grid reflection for Selected's rank inequalities.
def rank_edge_ok(+tag: Bool, +n: Nat, +m: Core<n>, +rank: Finite.Vec(Nat,n),
    +d: Index.At(n), +e: Index.At(n)) -> Bool:
  match tag:
    case True{}:
      DecideWF.imp_bool(
        Bool.and(explicit_abstract_at(n,m,d),EffCore.opt_idx_eq(n,EffCore.row_super(n,eff(n,m),e),Some{d})),
        DecideWF.is_le_nat(1n+Finite.get(Nat,n,rank,e),Finite.get(Nat,n,rank,d)))
    case False{}:
      DecideWF.imp_bool(
        Bool.and(Bool.not(explicit_abstract_at(n,m,d)),EffCore.opt_idx_eq(n,EffCore.row_parent(n,eff(n,m),d),Some{e})),
        DecideWF.is_le_nat(1n+Finite.get(Nat,n,rank,e),Finite.get(Nat,n,rank,d)))

def rank_inner_vec(+tag: Bool, +k: Nat, +n: Nat, +m: Core<n>, +rank: Finite.Vec(Nat,n),
    +d: Index.At(n), +es: Finite.Vec(Index.At(n),k)) -> Finite.Vec(Bool,k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match es:
        case Finite.Cell{e,rest}:
          Finite.Cell{rank_edge_ok(tag,n,m,rank,d,e),rank_inner_vec(tag,p,n,m,rank,d,rest)}

def get_rank_inner_vec(+tag: Bool, +k: Nat, +n: Nat, +m: Core<n>, +rank: Finite.Vec(Nat,n),
    +d: Index.At(n), +es: Finite.Vec(Index.At(n),k), +i: Index.At(k)) ->
    {Finite.get(Bool,k,rank_inner_vec(tag,k,n,m,rank,d,es),i) ==
      rank_edge_ok(tag,n,m,rank,d,Finite.get(Index.At(n),k,es,i)) : Bool}:
  match k:
    case 0n:
      Index.absurd({Finite.get(Bool,0n,rank_inner_vec(tag,0n,n,m,rank,d,es),i) ==
        rank_edge_ok(tag,n,m,rank,d,Finite.get(Index.At(n),0n,es,i)) : Bool},i)
    case 1n+p:
      match es:
        case Finite.Cell{e,rest}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_rank_inner_vec(tag,p,n,m,rank,d,rest,j)

def rank_outer_vec(+tag: Bool, +k: Nat, +n: Nat, +m: Core<n>, +rank: Finite.Vec(Nat,n),
    +ds: Finite.Vec(Index.At(n),k)) -> Finite.Vec(Bool,k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match ds:
        case Finite.Cell{d,rest}:
          Finite.Cell{EffCore.vec_all_true(n,rank_inner_vec(tag,n,n,m,rank,d,EffCore.indices_vec(n))),
            rank_outer_vec(tag,p,n,m,rank,rest)}

def get_rank_outer_vec(+tag: Bool, +k: Nat, +n: Nat, +m: Core<n>, +rank: Finite.Vec(Nat,n),
    +ds: Finite.Vec(Index.At(n),k), +i: Index.At(k)) ->
    {Finite.get(Bool,k,rank_outer_vec(tag,k,n,m,rank,ds),i) ==
      EffCore.vec_all_true(n,rank_inner_vec(tag,n,n,m,rank,Finite.get(Index.At(n),k,ds,i),EffCore.indices_vec(n))) : Bool}:
  match k:
    case 0n:
      Index.absurd({Finite.get(Bool,0n,rank_outer_vec(tag,0n,n,m,rank,ds),i) ==
        EffCore.vec_all_true(n,rank_inner_vec(tag,n,n,m,rank,Finite.get(Index.At(n),0n,ds,i),EffCore.indices_vec(n))) : Bool},i)
    case 1n+p:
      match ds:
        case Finite.Cell{d,rest}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_rank_outer_vec(tag,p,n,m,rank,rest,j)

def rank_grid_bool(+tag: Bool, +n: Nat, +m: Core<n>, +rank: Finite.Vec(Nat,n)) -> Bool:
  EffCore.vec_all_true(n,rank_outer_vec(tag,n,n,m,rank,EffCore.indices_vec(n)))

def rank_grid_at(+tag: Bool, +n: Nat, +m: Core<n>, +rank: Finite.Vec(Nat,n),
    +hok: {rank_grid_bool(tag,n,m,rank) == True{} : Bool},
    +d: Index.At(n), +e: Index.At(n)) -> {rank_edge_ok(tag,n,m,rank,d,e) == True{} : Bool}:
  +ivs: Finite.Vec(Index.At(n),n) = EffCore.indices_vec(n)
  +hrow_get: {EffCore.vec_all_true(n,rank_inner_vec(tag,n,n,m,rank,Finite.get(Index.At(n),n,ivs,d),ivs)) == True{} : Bool} =
    Equal.trans(Bool,
      EffCore.vec_all_true(n,rank_inner_vec(tag,n,n,m,rank,Finite.get(Index.At(n),n,ivs,d),ivs)),
      Finite.get(Bool,n,rank_outer_vec(tag,n,n,m,rank,ivs),d),True{},
      Equal.sym(Bool,Finite.get(Bool,n,rank_outer_vec(tag,n,n,m,rank,ivs),d),
        EffCore.vec_all_true(n,rank_inner_vec(tag,n,n,m,rank,Finite.get(Index.At(n),n,ivs,d),ivs)),
        get_rank_outer_vec(tag,n,n,m,rank,ivs,d)),
      EffCore.vec_all_at(n,rank_outer_vec(tag,n,n,m,rank,ivs),hok,d))
  +hrow: {EffCore.vec_all_true(n,rank_inner_vec(tag,n,n,m,rank,d,ivs)) == True{} : Bool} =
    Equal.trans(Bool,
      EffCore.vec_all_true(n,rank_inner_vec(tag,n,n,m,rank,d,ivs)),
      EffCore.vec_all_true(n,rank_inner_vec(tag,n,n,m,rank,Finite.get(Index.At(n),n,ivs,d),ivs)),True{},
      Equal.cong(Index.At(n),Bool,z => EffCore.vec_all_true(n,rank_inner_vec(tag,n,n,m,rank,z,ivs)),
        d,Finite.get(Index.At(n),n,ivs,d),
        Equal.sym(Index.At(n),Finite.get(Index.At(n),n,ivs,d),d,EffCore.get_indices_vec(n,d))),
      hrow_get)
  +hcell_get: {rank_edge_ok(tag,n,m,rank,d,Finite.get(Index.At(n),n,ivs,e)) == True{} : Bool} =
    Equal.trans(Bool,
      rank_edge_ok(tag,n,m,rank,d,Finite.get(Index.At(n),n,ivs,e)),
      Finite.get(Bool,n,rank_inner_vec(tag,n,n,m,rank,d,ivs),e),True{},
      Equal.sym(Bool,Finite.get(Bool,n,rank_inner_vec(tag,n,n,m,rank,d,ivs),e),
        rank_edge_ok(tag,n,m,rank,d,Finite.get(Index.At(n),n,ivs,e)),
        get_rank_inner_vec(tag,n,n,m,rank,d,ivs,e)),
      EffCore.vec_all_at(n,rank_inner_vec(tag,n,n,m,rank,d,ivs),hrow,e))
  Equal.trans(Bool,
    rank_edge_ok(tag,n,m,rank,d,e),
    rank_edge_ok(tag,n,m,rank,d,Finite.get(Index.At(n),n,ivs,e)),True{},
    Equal.cong(Index.At(n),Bool,z => rank_edge_ok(tag,n,m,rank,d,z),
      e,Finite.get(Index.At(n),n,ivs,e),
      Equal.sym(Index.At(n),Finite.get(Index.At(n),n,ivs,e),e,EffCore.get_indices_vec(n,e))),
    hcell_get)

def imp_false_refute(+a: Bool, +b: Bool, h: {DecideWF.imp_bool(a,b) == False{} : Bool},
    prove_b: @+ha: {a == True{} : Bool} -> {b == True{} : Bool}) -> Empty:
  match a:
    case False{}: Logic.false_true(Equal.sym(Bool,True{},False{},h))
    case True{}: Logic.false_true(Equal.trans(Bool,False{},b,True{},Equal.sym(Bool,b,False{},h),prove_b({==})))

def certify_rank_grid_inner(+tag: Bool, +n: Nat, +m: Core<n>, +rank: Finite.Vec(Nat,n), +d: Index.At(n),
    dec: Either<&2,&2,{EffCore.vec_all_true(n,rank_inner_vec(tag,n,n,m,rank,d,EffCore.indices_vec(n))) == True{} : Bool},
      EffCore.VecBad<n,rank_inner_vec(tag,n,n,m,rank,d,EffCore.indices_vec(n))>>,
    hbad_row: {EffCore.vec_all_true(n,rank_inner_vec(tag,n,n,m,rank,d,EffCore.indices_vec(n))) == False{} : Bool},
    refute: @+e: Index.At(n) -> {rank_edge_ok(tag,n,m,rank,d,e) == False{} : Bool} -> Empty) -> Empty:
  match dec:
    case Inl{htrue}:
      Logic.false_true(Equal.trans(Bool,False{},
        EffCore.vec_all_true(n,rank_inner_vec(tag,n,n,m,rank,d,EffCore.indices_vec(n))),True{},
        Equal.sym(Bool,EffCore.vec_all_true(n,rank_inner_vec(tag,n,n,m,rank,d,EffCore.indices_vec(n))),False{},hbad_row),
        htrue))
    case Inr{EffCore.VecBad{+j,hj}}:
      +ivs: Finite.Vec(Index.At(n),n) = EffCore.indices_vec(n)
      +e: Index.At(n) = Finite.get(Index.At(n),n,ivs,j)
      refute(e,Equal.trans(Bool,rank_edge_ok(tag,n,m,rank,d,e),
        Finite.get(Bool,n,rank_inner_vec(tag,n,n,m,rank,d,ivs),j),False{},
        Equal.sym(Bool,Finite.get(Bool,n,rank_inner_vec(tag,n,n,m,rank,d,ivs),j),
          rank_edge_ok(tag,n,m,rank,d,e),get_rank_inner_vec(tag,n,n,m,rank,d,ivs,j)),hj))

def certify_rank_grid(+tag: Bool, +n: Nat, +m: Core<n>, +rank: Finite.Vec(Nat,n),
    refute: @+d: Index.At(n) -> @+e: Index.At(n) -> {rank_edge_ok(tag,n,m,rank,d,e) == False{} : Bool} -> Empty) ->
    {rank_grid_bool(tag,n,m,rank) == True{} : Bool}:
  +ivs: Finite.Vec(Index.At(n),n) = EffCore.indices_vec(n)
  EffCore.vec_certify_all(n,rank_outer_vec(tag,n,n,m,rank,ivs),i => hbad => (
    +d: Index.At(n) = Finite.get(Index.At(n),n,ivs,i)
    +hbad_row: {EffCore.vec_all_true(n,rank_inner_vec(tag,n,n,m,rank,d,ivs)) == False{} : Bool} =
      Equal.trans(Bool,EffCore.vec_all_true(n,rank_inner_vec(tag,n,n,m,rank,d,ivs)),
        Finite.get(Bool,n,rank_outer_vec(tag,n,n,m,rank,ivs),i),False{},
        Equal.sym(Bool,Finite.get(Bool,n,rank_outer_vec(tag,n,n,m,rank,ivs),i),
          EffCore.vec_all_true(n,rank_inner_vec(tag,n,n,m,rank,d,ivs)),
          get_rank_outer_vec(tag,n,n,m,rank,ivs,i)),hbad)
    certify_rank_grid_inner(tag,n,m,rank,d,
      EffCore.vec_decide_all(n,rank_inner_vec(tag,n,n,m,rank,d,ivs)),hbad_row,e => he => refute(d,e,he))
  ))

def certify_subrank(+n: Nat, +m: Core<n>, +rank: Finite.Vec(Nat,n),
    subrank: @+d: Index.At(n) -> @+c: Index.At(n) ->
      {explicit_abstract_at(n,m,d) == True{} : Bool} ->
      {EffCore.row_super(n,eff(n,m),c) == Some{d} : Maybe<&2,Index.At(n)>} ->
      Order.LE(1n+Finite.get(Nat,n,rank,c),Finite.get(Nat,n,rank,d))) ->
    {rank_grid_bool(True{},n,m,rank) == True{} : Bool}:
  certify_rank_grid(True{},n,m,rank,d => c => hfalse =>
    imp_false_refute(
      Bool.and(explicit_abstract_at(n,m,d),EffCore.opt_idx_eq(n,EffCore.row_super(n,eff(n,m),c),Some{d})),
      DecideWF.is_le_nat(1n+Finite.get(Nat,n,rank,c),Finite.get(Nat,n,rank,d)),
      hfalse,
      hand => EffCore.le_to_bool(1n+Finite.get(Nat,n,rank,c),Finite.get(Nat,n,rank,d),
        subrank(d,c,
          Lookup.and_left(explicit_abstract_at(n,m,d),EffCore.opt_idx_eq(n,EffCore.row_super(n,eff(n,m),c),Some{d}),hand),
          EffCore.opt_idx_eq_sound(n,EffCore.row_super(n,eff(n,m),c),Some{d},
            Lookup.and_right(explicit_abstract_at(n,m,d),EffCore.opt_idx_eq(n,EffCore.row_super(n,eff(n,m),c),Some{d}),hand))))))

def certify_parentrank(+n: Nat, +m: Core<n>, +rank: Finite.Vec(Nat,n),
    parentrank: @+d: Index.At(n) -> @+p: Index.At(n) ->
      {explicit_abstract_at(n,m,d) == False{} : Bool} ->
      {EffCore.row_parent(n,eff(n,m),d) == Some{p} : Maybe<&2,Index.At(n)>} ->
      Order.LE(1n+Finite.get(Nat,n,rank,p),Finite.get(Nat,n,rank,d))) ->
    {rank_grid_bool(False{},n,m,rank) == True{} : Bool}:
  certify_rank_grid(False{},n,m,rank,d => p => hfalse =>
    imp_false_refute(
      Bool.and(Bool.not(explicit_abstract_at(n,m,d)),EffCore.opt_idx_eq(n,EffCore.row_parent(n,eff(n,m),d),Some{p})),
      DecideWF.is_le_nat(1n+Finite.get(Nat,n,rank,p),Finite.get(Nat,n,rank,d)),
      hfalse,
      hand => EffCore.le_to_bool(1n+Finite.get(Nat,n,rank,p),Finite.get(Nat,n,rank,d),
        parentrank(d,p,
          EffCore.not_true_to_false(explicit_abstract_at(n,m,d),
            Lookup.and_left(Bool.not(explicit_abstract_at(n,m,d)),EffCore.opt_idx_eq(n,EffCore.row_parent(n,eff(n,m),d),Some{p}),hand)),
          EffCore.opt_idx_eq_sound(n,EffCore.row_parent(n,eff(n,m),d),Some{p},
            Lookup.and_right(Bool.not(explicit_abstract_at(n,m,d)),EffCore.opt_idx_eq(n,EffCore.row_parent(n,eff(n,m),d),Some{p}),hand))))))

def subrank_bool_at(+n: Nat, +m: Core<n>, +rank: Finite.Vec(Nat,n),
    +hsub: {rank_grid_bool(True{},n,m,rank) == True{} : Bool},
    +d: Index.At(n), +c: Index.At(n),
    +hd: {explicit_abstract_at(n,m,d) == True{} : Bool},
    +hc: {EffCore.row_super(n,eff(n,m),c) == Some{d} : Maybe<&2,Index.At(n)>}) ->
    {DecideWF.is_le_nat(1n+Finite.get(Nat,n,rank,c),Finite.get(Nat,n,rank,d)) == True{} : Bool}:
  DecideWF.imp_sound(
    Bool.and(explicit_abstract_at(n,m,d),EffCore.opt_idx_eq(n,EffCore.row_super(n,eff(n,m),c),Some{d})),
    DecideWF.is_le_nat(1n+Finite.get(Nat,n,rank,c),Finite.get(Nat,n,rank,d)),
    rank_grid_at(True{},n,m,rank,hsub,d,c),
    Lookup.and_join(explicit_abstract_at(n,m,d),EffCore.opt_idx_eq(n,EffCore.row_super(n,eff(n,m),c),Some{d}),
      hd,EffCore.opt_idx_eq_complete(n,EffCore.row_super(n,eff(n,m),c),Some{d},hc)))

def parentrank_bool_at(+n: Nat, +m: Core<n>, +rank: Finite.Vec(Nat,n),
    +hpar: {rank_grid_bool(False{},n,m,rank) == True{} : Bool},
    +d: Index.At(n), +p: Index.At(n),
    +hd: {explicit_abstract_at(n,m,d) == False{} : Bool},
    +hp: {EffCore.row_parent(n,eff(n,m),d) == Some{p} : Maybe<&2,Index.At(n)>}) ->
    {DecideWF.is_le_nat(1n+Finite.get(Nat,n,rank,p),Finite.get(Nat,n,rank,d)) == True{} : Bool}:
  DecideWF.imp_sound(
    Bool.and(Bool.not(explicit_abstract_at(n,m,d)),EffCore.opt_idx_eq(n,EffCore.row_parent(n,eff(n,m),d),Some{p})),
    DecideWF.is_le_nat(1n+Finite.get(Nat,n,rank,p),Finite.get(Nat,n,rank,d)),
    rank_grid_at(False{},n,m,rank,hpar,d,p),
    Lookup.and_join(Bool.not(explicit_abstract_at(n,m,d)),EffCore.opt_idx_eq(n,EffCore.row_parent(n,eff(n,m),d),Some{p}),
      Equal.cong(Bool,Bool,Bool.not,explicit_abstract_at(n,m,d),False{},hd),
      EffCore.opt_idx_eq_complete(n,EffCore.row_parent(n,eff(n,m),d),Some{p},hp)))

# Grounded reachability via rank-guided AllIndex walk (excludes recursive orphan islands).
def ExplicitCoverSlot(+n: Nat, -U: Data, +m: Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n)) -> Type:
  {explicit_abstract_at(n,m,d) == True{} : Bool} -> Structural.AbstractCoverAt(n,U,eff(n,m),s,d)

def ExplicitCoverTable(+n: Nat, -U: Data, +m: Core<n>, +s: Structural.Configuration<n,U>) -> Type:
  EffCore.AllIndex(n,d => ExplicitCoverSlot(n,U,m,s,d))

def parentless_not_explicit_absurd(+n: Nat, +m: Core<n>,
    +wf: EffCore.WellFormed<n,eff(n,m)>,
    par_none_exp: @+d: Index.At(n) ->
      {EffCore.row_parent(n,eff(n,m),d) == None{} : Maybe<&2,Index.At(n)>} ->
      {EffCore.row_abstract(n,eff(n,m),d) == True{} : Bool} ->
      {explicit_abstract_at(n,m,d) == True{} : Bool},
    +cur: Index.At(n),
    +hp_none: {EffCore.row_parent(n,eff(n,m),cur) == None{} : Maybe<&2,Index.At(n)>},
    +heqr_f: {EffCore.idx_eq(n,cur,EffCore.core_root(n,eff(n,m))) == False{} : Bool},
    +hexp_f: {explicit_abstract_at(n,m,cur) == False{} : Bool}) -> Empty:
  +habs: {EffCore.row_abstract(n,eff(n,m),cur) == True{} : Bool} =
    EffCore.wf_parentless_abstract(n,eff(n,m),wf,cur,hp_none,
      hcr => Logic.false_true(Equal.trans(Bool,False{},EffCore.idx_eq(n,cur,EffCore.core_root(n,eff(n,m))),True{},
        Equal.sym(Bool,EffCore.idx_eq(n,cur,EffCore.core_root(n,eff(n,m))),False{},heqr_f),
        EffCore.idx_eq_complete(n,cur,EffCore.core_root(n,eff(n,m)),hcr))))
  Logic.false_true(Equal.trans(Bool,False{},explicit_abstract_at(n,m,cur),True{},
    Equal.sym(Bool,explicit_abstract_at(n,m,cur),False{},hexp_f),
    par_none_exp(cur,hp_none,habs)))

def reaches_step_sub(+p: Nat, +n: Nat, -U: Data, +m: Core<n>,
    +rank: Finite.Vec(Nat,n), +hsub: {rank_grid_bool(True{},n,m,rank) == True{} : Bool},
    +s: Structural.Configuration<n,U>, +emb: Finite.Vec(Index.At(n),1n+p), +piv: Index.At(1n+p),
    +cur: Index.At(n), +y: U,
    +hpiv: {Finite.get(Index.At(n),1n+p,emb,piv) == cur : Index.At(n)},
    +hexp_t: {explicit_abstract_at(n,m,cur) == True{} : Bool},
    +hinv: {Structural.inv_bool(False{},n,rank,1n+p,emb,cur) == True{} : Bool},
    wit: &c: Index.At(n) ->
      ({EffCore.row_super(n,eff(n,m),c) == Some{cur} : Maybe<&2,Index.At(n)>} & Structural.InHead(n,U,s,c,y)),
    rec: @+c: Index.At(n) ->
      {Structural.inv_bool(False{},n,rank,p,Structural.skip_subvec(p,n,emb,piv),c) == True{} : Bool} ->
      Structural.InHead(n,U,s,c,y) -> Structural.Reaches<n,U,s,y>) -> Structural.Reaches<n,U,s,y>:
  match wit:
    case (+c,(+hsup,hcy)):
      rec(c,
        Structural.inv_step(False{},p,n,rank,emb,piv,cur,c,hpiv,hinv,
          subrank_bool_at(n,m,rank,hsub,cur,c,hexp_t,hsup)),
        hcy)

def reaches_step_par_y_go(+p: Nat, +n: Nat, -U: Data, +m: Core<n>,
    +rank: Finite.Vec(Nat,n), +hpar: {rank_grid_bool(False{},n,m,rank) == True{} : Bool},
    +s: Structural.Configuration<n,U>, +emb: Finite.Vec(Index.At(n),1n+p), +piv: Index.At(1n+p),
    +cur: Index.At(n), +par_d: Index.At(n), +y: U,
    +hpiv: {Finite.get(Index.At(n),1n+p,emb,piv) == cur : Index.At(n)},
    +hexp_f: {explicit_abstract_at(n,m,cur) == False{} : Bool},
    +hp: {EffCore.row_parent(n,eff(n,m),cur) == Some{par_d} : Maybe<&2,Index.At(n)>},
    +hinv: {Structural.inv_bool(False{},n,rank,1n+p,emb,cur) == True{} : Bool},
    +z: U, hcont: Structural.InContains(n,U,s,cur,z,y), hz: Structural.InHead(n,U,s,par_d,z),
    rec: @+z2: U ->
      {Structural.inv_bool(False{},n,rank,p,Structural.skip_subvec(p,n,emb,piv),par_d) == True{} : Bool} ->
      Structural.InHead(n,U,s,par_d,z2) -> Structural.Reaches<n,U,s,z2>) -> Structural.Reaches<n,U,s,y>:
  Structural.reaches_snoc(n,U,s,cur,z,y,
    rec(z,
      Structural.inv_step(False{},p,n,rank,emb,piv,cur,par_d,hpiv,hinv,
        parentrank_bool_at(n,m,rank,hpar,cur,par_d,hexp_f,hp)),
      hz),
    hcont)

def reaches_step_par_y(+p: Nat, +n: Nat, -U: Data, +m: Core<n>,
    +rank: Finite.Vec(Nat,n), +hpar: {rank_grid_bool(False{},n,m,rank) == True{} : Bool},
    +s: Structural.Configuration<n,U>, +emb: Finite.Vec(Index.At(n),1n+p), +piv: Index.At(1n+p),
    +cur: Index.At(n), +par_d: Index.At(n), +y: U,
    +hpiv: {Finite.get(Index.At(n),1n+p,emb,piv) == cur : Index.At(n)},
    +hexp_f: {explicit_abstract_at(n,m,cur) == False{} : Bool},
    +hp: {EffCore.row_parent(n,eff(n,m),cur) == Some{par_d} : Maybe<&2,Index.At(n)>},
    +hinv: {Structural.inv_bool(False{},n,rank,1n+p,emb,cur) == True{} : Bool},
    wit: &z: U -> (Structural.InContains(n,U,s,cur,z,y) & Structural.InHead(n,U,s,par_d,z)),
    rec: @+z: U ->
      {Structural.inv_bool(False{},n,rank,p,Structural.skip_subvec(p,n,emb,piv),par_d) == True{} : Bool} ->
      Structural.InHead(n,U,s,par_d,z) -> Structural.Reaches<n,U,s,z>) -> Structural.Reaches<n,U,s,y>:
  match wit:
    case (z,(hcont,hz)):
      reaches_step_par_y_go(p,n,U,m,rank,hpar,s,emb,piv,cur,par_d,y,hpiv,hexp_f,hp,hinv,z,hcont,hz,rec)

def reaches_step_par(+p: Nat, +n: Nat, -U: Data, +m: Core<n>,
    +wf: EffCore.WellFormed<n,eff(n,m)>,
    +rank: Finite.Vec(Nat,n), +hpar: {rank_grid_bool(False{},n,m,rank) == True{} : Bool},
    +s: Structural.Configuration<n,U>, +emb: Finite.Vec(Index.At(n),1n+p), +piv: Index.At(1n+p),
    +cur: Index.At(n), +y: U,
    +par_opt: Maybe<&2,Index.At(n)>, +hpar_opt: {EffCore.row_parent(n,eff(n,m),cur) == par_opt : Maybe<&2,Index.At(n)>},
    +hpiv: {Finite.get(Index.At(n),1n+p,emb,piv) == cur : Index.At(n)},
    +heqr_f: {EffCore.idx_eq(n,cur,EffCore.core_root(n,eff(n,m))) == False{} : Bool},
    +hexp_f: {explicit_abstract_at(n,m,cur) == False{} : Bool},
    +hinv: {Structural.inv_bool(False{},n,rank,1n+p,emb,cur) == True{} : Bool},
    +hy: Structural.InHead(n,U,s,cur,y),
    par_none_exp: @+d: Index.At(n) ->
      {EffCore.row_parent(n,eff(n,m),d) == None{} : Maybe<&2,Index.At(n)>} ->
      {EffCore.row_abstract(n,eff(n,m),d) == True{} : Bool} ->
      {explicit_abstract_at(n,m,d) == True{} : Bool},
    pslot_piv: Structural.ParentStepSlot(n,U,eff(n,m),s,Finite.get(Index.At(n),1n+p,emb,piv)),
    rec: (@+d: Index.At(n) ->
      {EffCore.row_parent(n,eff(n,m),d) == None{} : Maybe<&2,Index.At(n)>} ->
      {EffCore.row_abstract(n,eff(n,m),d) == True{} : Bool} ->
      {explicit_abstract_at(n,m,d) == True{} : Bool}) ->
      @+par_d: Index.At(n) -> @+z: U ->
      {Structural.inv_bool(False{},n,rank,p,Structural.skip_subvec(p,n,emb,piv),par_d) == True{} : Bool} ->
      Structural.InHead(n,U,s,par_d,z) -> Structural.Reaches<n,U,s,z>) -> Structural.Reaches<n,U,s,y>:
  match par_opt:
    case None{}:
      Index.absurd(Structural.Reaches<n,U,s,y>,
        parentless_not_explicit_absurd(n,m,wf,par_none_exp,cur,hpar_opt,heqr_f,hexp_f))
    case Some{+par_d}:
      pslot_cur: Structural.ParentStepSlot(n,U,eff(n,m),s,cur) =
        (%hpiv : Structural.ParentStepSlot(n,U,eff(n,m),s,_)
         pslot_piv)
      reaches_step_par_y(p,n,U,m,rank,hpar,s,emb,piv,cur,par_d,y,hpiv,hexp_f,hpar_opt,hinv,
        pslot_cur(par_d,hpar_opt,y,hy),rec(par_none_exp,par_d))

def reaches_step_root(+p: Nat, +n: Nat, -U: Data, +m: Core<n>,
    +wf: EffCore.WellFormed<n,eff(n,m)>,
    +rank: Finite.Vec(Nat,n), +hpar: {rank_grid_bool(False{},n,m,rank) == True{} : Bool},
    +s: Structural.Configuration<n,U>, +emb: Finite.Vec(Index.At(n),1n+p), +piv: Index.At(1n+p),
    +cur: Index.At(n), +y: U,
    +eqr: Bool, +heqr: {EffCore.idx_eq(n,cur,EffCore.core_root(n,eff(n,m))) == eqr : Bool},
    +hpiv: {Finite.get(Index.At(n),1n+p,emb,piv) == cur : Index.At(n)},
    +hexp_f: {explicit_abstract_at(n,m,cur) == False{} : Bool},
    +hinv: {Structural.inv_bool(False{},n,rank,1n+p,emb,cur) == True{} : Bool},
    +hy: Structural.InHead(n,U,s,cur,y),
    root_only: @+z: U -> Structural.InHead(n,U,s,EffCore.core_root(n,eff(n,m)),z) -> {z == Structural.config_root(n,U,s) : U},
    par_none_exp: @+d: Index.At(n) ->
      {EffCore.row_parent(n,eff(n,m),d) == None{} : Maybe<&2,Index.At(n)>} ->
      {EffCore.row_abstract(n,eff(n,m),d) == True{} : Bool} ->
      {explicit_abstract_at(n,m,d) == True{} : Bool},
    pslot_piv: Structural.ParentStepSlot(n,U,eff(n,m),s,Finite.get(Index.At(n),1n+p,emb,piv)),
    rec: (@+z: U -> Structural.InHead(n,U,s,EffCore.core_root(n,eff(n,m)),z) -> {z == Structural.config_root(n,U,s) : U}) ->
      (@+d: Index.At(n) ->
        {EffCore.row_parent(n,eff(n,m),d) == None{} : Maybe<&2,Index.At(n)>} ->
        {EffCore.row_abstract(n,eff(n,m),d) == True{} : Bool} ->
        {explicit_abstract_at(n,m,d) == True{} : Bool}) ->
      @+par_d: Index.At(n) -> @+z: U ->
      {Structural.inv_bool(False{},n,rank,p,Structural.skip_subvec(p,n,emb,piv),par_d) == True{} : Bool} ->
      Structural.InHead(n,U,s,par_d,z) -> Structural.Reaches<n,U,s,z>) -> Structural.Reaches<n,U,s,y>:
  match eqr:
    case True{}:
      +hcr: {cur == EffCore.core_root(n,eff(n,m)) : Index.At(n)} =
        EffCore.idx_eq_sound(n,cur,EffCore.core_root(n,eff(n,m)),heqr)
      +hy_eq: {y == Structural.config_root(n,U,s) : U} =
        root_only(y,Structural.cast_in_head_decl(n,U,s,cur,EffCore.core_root(n,eff(n,m)),y,hcr,hy))
      Structural.reaches_cast(n,U,s,Structural.config_root(n,U,s),y,
        Equal.sym(U,y,Structural.config_root(n,U,s),hy_eq),Structural.reaches_refl(n,U,s))
    case False{}:
      reaches_step_par(p,n,U,m,wf,rank,hpar,s,emb,piv,cur,y,
        EffCore.row_parent(n,eff(n,m),cur),{==},hpiv,heqr,hexp_f,hinv,hy,par_none_exp,pslot_piv,rec(root_only))

def reaches_step_flag(+p: Nat, +n: Nat, -U: Data, +m: Core<n>,
    +wf: EffCore.WellFormed<n,eff(n,m)>,
    +rank: Finite.Vec(Nat,n),
    +hsub: {rank_grid_bool(True{},n,m,rank) == True{} : Bool},
    +hpar: {rank_grid_bool(False{},n,m,rank) == True{} : Bool},
    +s: Structural.Configuration<n,U>, +emb: Finite.Vec(Index.At(n),1n+p), +piv: Index.At(1n+p),
    +cur: Index.At(n), +y: U,
    +exp_flag: Bool, +hexp: {explicit_abstract_at(n,m,cur) == exp_flag : Bool},
    +hpiv: {Finite.get(Index.At(n),1n+p,emb,piv) == cur : Index.At(n)},
    +hinv: {Structural.inv_bool(False{},n,rank,1n+p,emb,cur) == True{} : Bool},
    +hy: Structural.InHead(n,U,s,cur,y),
    root_only: @+z: U -> Structural.InHead(n,U,s,EffCore.core_root(n,eff(n,m)),z) -> {z == Structural.config_root(n,U,s) : U},
    par_none_exp: @+d: Index.At(n) ->
      {EffCore.row_parent(n,eff(n,m),d) == None{} : Maybe<&2,Index.At(n)>} ->
      {EffCore.row_abstract(n,eff(n,m),d) == True{} : Bool} ->
      {explicit_abstract_at(n,m,d) == True{} : Bool},
    cov_piv: ExplicitCoverSlot(n,U,m,s,Finite.get(Index.At(n),1n+p,emb,piv)),
    pslot_piv: Structural.ParentStepSlot(n,U,eff(n,m),s,Finite.get(Index.At(n),1n+p,emb,piv)),
    rec: (@+z: U -> Structural.InHead(n,U,s,EffCore.core_root(n,eff(n,m)),z) -> {z == Structural.config_root(n,U,s) : U}) ->
      (@+d: Index.At(n) ->
        {EffCore.row_parent(n,eff(n,m),d) == None{} : Maybe<&2,Index.At(n)>} ->
        {EffCore.row_abstract(n,eff(n,m),d) == True{} : Bool} ->
        {explicit_abstract_at(n,m,d) == True{} : Bool}) ->
      @+nxt: Index.At(n) -> @+z: U ->
      {Structural.inv_bool(False{},n,rank,p,Structural.skip_subvec(p,n,emb,piv),nxt) == True{} : Bool} ->
      Structural.InHead(n,U,s,nxt,z) -> Structural.Reaches<n,U,s,z>) -> Structural.Reaches<n,U,s,y>:
  match exp_flag:
    case True{}:
      cov_cur: ExplicitCoverSlot(n,U,m,s,cur) =
        (%hpiv : ExplicitCoverSlot(n,U,m,s,_)
         cov_piv)
      reaches_step_sub(p,n,U,m,rank,hsub,s,emb,piv,cur,y,hpiv,hexp,hinv,cov_cur(hexp,y,hy),
        c => hinv2 => hcy => rec(root_only,par_none_exp,c,y,hinv2,hcy))
    case False{}:
      reaches_step_root(p,n,U,m,wf,rank,hpar,s,emb,piv,cur,y,
        EffCore.idx_eq(n,cur,EffCore.core_root(n,eff(n,m))),{==},
        hpiv,hexp,hinv,hy,root_only,par_none_exp,pslot_piv,rec)

def reaches_step_split(+p: Nat, +n: Nat, -U: Data, +m: Core<n>,
    +wf: EffCore.WellFormed<n,eff(n,m)>,
    +rank: Finite.Vec(Nat,n),
    +hsub: {rank_grid_bool(True{},n,m,rank) == True{} : Bool},
    +hpar: {rank_grid_bool(False{},n,m,rank) == True{} : Bool},
    +s: Structural.Configuration<n,U>, +emb: Finite.Vec(Index.At(n),1n+p), +piv: Index.At(1n+p),
    +cur: Index.At(n), +y: U,
    +hpiv: {Finite.get(Index.At(n),1n+p,emb,piv) == cur : Index.At(n)},
    +hinv: {Structural.inv_bool(False{},n,rank,1n+p,emb,cur) == True{} : Bool},
    +hy: Structural.InHead(n,U,s,cur,y),
    root_only: @+z: U -> Structural.InHead(n,U,s,EffCore.core_root(n,eff(n,m)),z) -> {z == Structural.config_root(n,U,s) : U},
    par_none_exp: @+d: Index.At(n) ->
      {EffCore.row_parent(n,eff(n,m),d) == None{} : Maybe<&2,Index.At(n)>} ->
      {EffCore.row_abstract(n,eff(n,m),d) == True{} : Bool} ->
      {explicit_abstract_at(n,m,d) == True{} : Bool},
    sp_cov: ExplicitCoverSlot(n,U,m,s,Finite.get(Index.At(n),1n+p,emb,piv)) &
      EffCore.AllIndex(p,j => ExplicitCoverSlot(n,U,m,s,Finite.get(Index.At(n),p,Structural.skip_subvec(p,n,emb,piv),j))),
    sp_par: Structural.ParentStepSlot(n,U,eff(n,m),s,Finite.get(Index.At(n),1n+p,emb,piv)) &
      EffCore.AllIndex(p,j => Structural.ParentStepSlot(n,U,eff(n,m),s,Finite.get(Index.At(n),p,Structural.skip_subvec(p,n,emb,piv),j))),
    rec: (@+z: U -> Structural.InHead(n,U,s,EffCore.core_root(n,eff(n,m)),z) -> {z == Structural.config_root(n,U,s) : U}) ->
      (@+d: Index.At(n) ->
        {EffCore.row_parent(n,eff(n,m),d) == None{} : Maybe<&2,Index.At(n)>} ->
        {EffCore.row_abstract(n,eff(n,m),d) == True{} : Bool} ->
        {explicit_abstract_at(n,m,d) == True{} : Bool}) ->
      @+nxt: Index.At(n) -> @+z: U ->
      {Structural.inv_bool(False{},n,rank,p,Structural.skip_subvec(p,n,emb,piv),nxt) == True{} : Bool} ->
      Structural.InHead(n,U,s,nxt,z) ->
      EffCore.AllIndex(p,j => ExplicitCoverSlot(n,U,m,s,Finite.get(Index.At(n),p,Structural.skip_subvec(p,n,emb,piv),j))) ->
      EffCore.AllIndex(p,j => Structural.ParentStepSlot(n,U,eff(n,m),s,Finite.get(Index.At(n),p,Structural.skip_subvec(p,n,emb,piv),j))) ->
      Structural.Reaches<n,U,s,z>) -> Structural.Reaches<n,U,s,y>:
  match sp_cov:
    case (cov_piv,cov_rest):
      match sp_par:
        case (pslot_piv,ptab_rest):
          reaches_step_flag(p,n,U,m,wf,rank,hsub,hpar,s,emb,piv,cur,y,
            explicit_abstract_at(n,m,cur),{==},hpiv,hinv,hy,root_only,par_none_exp,cov_piv,pslot_piv,
            ro2 => pne2 => nxt => z => hinv2 => hz => rec(ro2,pne2,nxt,z,hinv2,hz,cov_rest,ptab_rest))

def reaches_step_piv(+p: Nat, +n: Nat, -U: Data, +m: Core<n>,
    +wf: EffCore.WellFormed<n,eff(n,m)>,
    +rank: Finite.Vec(Nat,n),
    +hsub: {rank_grid_bool(True{},n,m,rank) == True{} : Bool},
    +hpar: {rank_grid_bool(False{},n,m,rank) == True{} : Bool},
    +s: Structural.Configuration<n,U>, +emb: Finite.Vec(Index.At(n),1n+p),
    +cur: Index.At(n), +y: U,
    +hinv: {Structural.inv_bool(False{},n,rank,1n+p,emb,cur) == True{} : Bool},
    +hy: Structural.InHead(n,U,s,cur,y),
    root_only: @+z: U -> Structural.InHead(n,U,s,EffCore.core_root(n,eff(n,m)),z) -> {z == Structural.config_root(n,U,s) : U},
    par_none_exp: @+d: Index.At(n) ->
      {EffCore.row_parent(n,eff(n,m),d) == None{} : Maybe<&2,Index.At(n)>} ->
      {EffCore.row_abstract(n,eff(n,m),d) == True{} : Bool} ->
      {explicit_abstract_at(n,m,d) == True{} : Bool},
    cov_tab: EffCore.AllIndex(1n+p,j => ExplicitCoverSlot(n,U,m,s,Finite.get(Index.At(n),1n+p,emb,j))),
    ptab: EffCore.AllIndex(1n+p,j => Structural.ParentStepSlot(n,U,eff(n,m),s,Finite.get(Index.At(n),1n+p,emb,j))),
    found: &piv: Index.At(1n+p) -> {Finite.get(Index.At(n),1n+p,emb,piv) == cur : Index.At(n)},
    rec: (@+z: U -> Structural.InHead(n,U,s,EffCore.core_root(n,eff(n,m)),z) -> {z == Structural.config_root(n,U,s) : U}) ->
      (@+d: Index.At(n) ->
        {EffCore.row_parent(n,eff(n,m),d) == None{} : Maybe<&2,Index.At(n)>} ->
        {EffCore.row_abstract(n,eff(n,m),d) == True{} : Bool} ->
        {explicit_abstract_at(n,m,d) == True{} : Bool}) ->
      @+piv: Index.At(1n+p) -> @+nxt: Index.At(n) -> @+z: U ->
      {Structural.inv_bool(False{},n,rank,p,Structural.skip_subvec(p,n,emb,piv),nxt) == True{} : Bool} ->
      Structural.InHead(n,U,s,nxt,z) ->
      EffCore.AllIndex(p,j => ExplicitCoverSlot(n,U,m,s,Finite.get(Index.At(n),p,Structural.skip_subvec(p,n,emb,piv),j))) ->
      EffCore.AllIndex(p,j => Structural.ParentStepSlot(n,U,eff(n,m),s,Finite.get(Index.At(n),p,Structural.skip_subvec(p,n,emb,piv),j))) ->
      Structural.Reaches<n,U,s,z>) -> Structural.Reaches<n,U,s,y>:
  match found:
    case (+piv,hpiv):
      reaches_step_split(p,n,U,m,wf,rank,hsub,hpar,s,emb,piv,cur,y,hpiv,hinv,hy,root_only,par_none_exp,
        Structural.split_emb_all(p,n,v => ExplicitCoverSlot(n,U,m,s,v),emb,piv,cov_tab),
        Structural.split_emb_all(p,n,v => Structural.ParentStepSlot(n,U,eff(n,m),s,v),emb,piv,ptab),
        ro2 => pne2 => nxt => z => hinv2 => hz => c2 => p2 => rec(ro2,pne2,piv,nxt,z,hinv2,hz,c2,p2))

def reaches_rem(+rem: Nat, +n: Nat, -U: Data, +m: Core<n>,
    +wf: EffCore.WellFormed<n,eff(n,m)>,
    +rank: Finite.Vec(Nat,n),
    +hsub: {rank_grid_bool(True{},n,m,rank) == True{} : Bool},
    +hpar: {rank_grid_bool(False{},n,m,rank) == True{} : Bool},
    +s: Structural.Configuration<n,U>, +emb: Finite.Vec(Index.At(n),rem),
    +cur: Index.At(n), +y: U,
    +hinv: {Structural.inv_bool(False{},n,rank,rem,emb,cur) == True{} : Bool},
    +hy: Structural.InHead(n,U,s,cur,y),
    root_only: @+z: U -> Structural.InHead(n,U,s,EffCore.core_root(n,eff(n,m)),z) -> {z == Structural.config_root(n,U,s) : U},
    par_none_exp: @+d: Index.At(n) ->
      {EffCore.row_parent(n,eff(n,m),d) == None{} : Maybe<&2,Index.At(n)>} ->
      {EffCore.row_abstract(n,eff(n,m),d) == True{} : Bool} ->
      {explicit_abstract_at(n,m,d) == True{} : Bool},
    cov_tab: EffCore.AllIndex(rem,j => ExplicitCoverSlot(n,U,m,s,Finite.get(Index.At(n),rem,emb,j))),
    ptab: EffCore.AllIndex(rem,j => Structural.ParentStepSlot(n,U,eff(n,m),s,Finite.get(Index.At(n),rem,emb,j)))) ->
    Structural.Reaches<n,U,s,y>:
  match rem:
    case 0n:
      Structural.creach_empty_cur(n,U,s,cur,y,
        Structural.inv_find_cur(False{},n,rank,0n,Unit{},cur,
          (%Equal.sym(Finite.Vec(Index.At(n),0n),Unit{},emb,Structural.unit_vec_eq(Index.At(n),emb)) :
            {Structural.inv_bool(False{},n,rank,0n,_,cur) == True{} : Bool}
           hinv)))
    case 1n+p:
      reaches_step_piv(p,n,U,m,wf,rank,hsub,hpar,s,emb,cur,y,hinv,hy,root_only,par_none_exp,cov_tab,ptab,
        Structural.inv_find_cur(False{},n,rank,1n+p,emb,cur,hinv),
        ro2 => pne2 => piv => nxt => z => hinv2 => hz => c2 => p2 =>
          reaches_rem(p,n,U,m,wf,rank,hsub,hpar,s,Structural.skip_subvec(p,n,emb,piv),nxt,z,hinv2,hz,ro2,pne2,c2,p2))

def reaches_split(+n: Nat, -U: Data, +m: Core<n>,
    +wf: EffCore.WellFormed<n,eff(n,m)>,
    +rank: Finite.Vec(Nat,n),
    +hsub: {rank_grid_bool(True{},n,m,rank) == True{} : Bool},
    +hpar: {rank_grid_bool(False{},n,m,rank) == True{} : Bool},
    +s: Structural.Configuration<n,U>, +x: U,
    sp: Either<&1,&1,{x == Structural.config_root(n,U,s) : U},
      &d: Index.At(n) -> (({d == EffCore.core_root(n,eff(n,m)) : Index.At(n)} -> Empty) & Structural.InHead(n,U,s,d,x))>,
    root_only: @+z: U -> Structural.InHead(n,U,s,EffCore.core_root(n,eff(n,m)),z) -> {z == Structural.config_root(n,U,s) : U},
    par_none_exp: @+d: Index.At(n) ->
      {EffCore.row_parent(n,eff(n,m),d) == None{} : Maybe<&2,Index.At(n)>} ->
      {EffCore.row_abstract(n,eff(n,m),d) == True{} : Bool} ->
      {explicit_abstract_at(n,m,d) == True{} : Bool},
    cov_tab: ExplicitCoverTable(n,U,m,s),
    ptab: Structural.ParentStepTable(n,U,eff(n,m),s)) -> Structural.Reaches<n,U,s,x>:
  match sp:
    case Inl{heq}:
      Structural.reaches_cast(n,U,s,Structural.config_root(n,U,s),x,
        Equal.sym(U,x,Structural.config_root(n,U,s),heq),Structural.reaches_refl(n,U,s))
    case Inr{(+d,(hne,hdx))}:
      +ivs: Finite.Vec(Index.At(n),n) = EffCore.indices_vec(n)
      reaches_rem(n,n,U,m,wf,rank,hsub,hpar,s,ivs,d,x,
        Structural.inv_init(False{},n,rank,d),hdx,root_only,par_none_exp,
        Structural.transport_indices_vec(n,v => ExplicitCoverSlot(n,U,m,s,v),cov_tab),
        Structural.transport_indices_vec(n,v => Structural.ParentStepSlot(n,U,eff(n,m),s,v),ptab))

# [proof->req~clafer-inherited-realization~1]
def reaches(+n: Nat, -U: Data, +m: Core<n>,
    +wf: EffCore.WellFormed<n,eff(n,m)>,
    selected: Selected(n,m),
    +s: Structural.Configuration<n,U>,
    rooted: Structural.Rooted(n,U,eff(n,m),s),
    cov_tab: ExplicitCoverTable(n,U,m,s),
    ptab: Structural.ParentStepTable(n,U,eff(n,m),s),
    +x: U) -> Structural.Reaches<n,U,s,x>:
  match selected:
    case (exp_ok,(par_none_exp,(sup_ok,(tgt_ok,(+rank,(subrank,parentrank)))))):
      match rooted:
        case ((hroot_in,root_only),(no_nonroot,cover_all)):
          reaches_split(n,U,m,wf,rank,
            certify_subrank(n,m,rank,subrank),
            certify_parentrank(n,m,rank,parentrank),
            s,x,cover_all(x),root_only,par_none_exp,cov_tab,ptab)
