import Base
import ./Lookup.bend as Lookup
import ./Input.bend as CompileInput
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../syntax/Kinds.bend as Kinds
import ../syntax/Lists.bend as Lists
import ../syntax/Resolution.bend as SyntaxResolution
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../validity/Facts.bend as Facts
import ../validity/Rank.bend as ValRank
import ../validity/WellFormed.bend as WellFormed
import ../mcs_family/Reference.bend as FamilyRef
import ../../DPGraph/signature/Vocabulary.bend as Bounds
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/semantic/Fixture.bend as Logic

# Reusable sound boolean checker producing WellFormed.WellFormed<ast> from {check_wf(ast, table) == True{}}.

def imp_bool(a: Bool, b: Bool) -> Bool:
  match a:
    case False{}: True{}
    case True{}: b

def imp_sound(+a: Bool, -b: Bool, himp: {imp_bool(a,b) == True{} : Bool}, ha: {a == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case False{}: Index.absurd({b == True{} : Bool},Logic.false_true(ha))
    case True{}: himp

def is_le_nat(+m: Nat, +n: Nat) -> Bool:
  match m:
    case 0n: True{}
    case 1n+p:
      match n:
        case 0n: False{}
        case 1n+q: is_le_nat(p,q)

def le_of_bool(+m: Nat, +n: Nat, h: {is_le_nat(m,n) == True{} : Bool}) -> Order.LE(m,n):
  match m:
    case 0n: Unit{}
    case 1n+p:
      match n:
        case 0n: Index.absurd(Empty,Logic.false_true(h))
        case 1n+q: le_of_bool(p,q,h)

def valid_range_bool(r: Bounds.Range) -> Bool:
  match r:
    case Bounds.Range{lo,hi}:
      match hi:
        case Bounds.Finite{n}: is_le_nat(lo,n)
        case Bounds.Unbounded{}: True{}

def valid_range_sound(+r: Bounds.Range, h: {valid_range_bool(r) == True{} : Bool}) -> Defaults.ValidRange(r):
  match r:
    case Bounds.Range{lo,hi}:
      match hi:
        case Bounds.Finite{n}: le_of_bool(lo,n,h)
        case Bounds.Unbounded{}: Unit{}

def bound_eq(a: Bounds.Upper, b: Bounds.Upper) -> Bool:
  match a:
    case Bounds.Finite{m}:
      match b:
        case Bounds.Finite{n}: Nat.is_eq(m,n)
        case Bounds.Unbounded{}: False{}
    case Bounds.Unbounded{}:
      match b:
        case Bounds.Finite{n}: False{}
        case Bounds.Unbounded{}: True{}

def bound_eq_sound(+a: Bounds.Upper, +b: Bounds.Upper, h: {bound_eq(a,b) == True{} : Bool}) -> {a == b : Bounds.Upper}:
  match a:
    case Bounds.Finite{m}:
      match b:
        case Bounds.Finite{n}: Equal.cong(Nat,Bounds.Upper,x => Bounds.Finite{x},m,n,Facts.eq_sound(m,n,h))
        case Bounds.Unbounded{}: Index.absurd({Bounds.Finite{m} == Bounds.Unbounded{} : Bounds.Upper},Logic.false_true(h))
    case Bounds.Unbounded{}:
      match b:
        case Bounds.Finite{n}: Index.absurd({Bounds.Unbounded{} == Bounds.Finite{n} : Bounds.Upper},Logic.false_true(h))
        case Bounds.Unbounded{}: {==}

def range_eq(a: Bounds.Range, b: Bounds.Range) -> Bool:
  match a b:
    case Bounds.Range{la,ha} Bounds.Range{lb,hb}: Bool.and(Nat.is_eq(la,lb),bound_eq(ha,hb))

def range_eq_sound(+a: Bounds.Range, +b: Bounds.Range, +h: {range_eq(a,b) == True{} : Bool}) -> {a == b : Bounds.Range}:
  match a b:
    case Bounds.Range{la,ha} Bounds.Range{lb,hb}:
      +hl: {la == lb : Nat} = Facts.eq_sound(la,lb,Lookup.and_left(Nat.is_eq(la,lb),bound_eq(ha,hb),h))
      +hh: {ha == hb : Bounds.Upper} = bound_eq_sound(ha,hb,Lookup.and_right(Nat.is_eq(la,lb),bound_eq(ha,hb),h))
      Equal.trans(Bounds.Range,Bounds.Range{la,ha},Bounds.Range{lb,ha},Bounds.Range{lb,hb},
        Equal.cong(Nat,Bounds.Range,x => Bounds.Range{x,ha},la,lb,hl),
        Equal.cong(Bounds.Upper,Bounds.Range,y => Bounds.Range{lb,y},ha,hb,hh))

def group_card_eq(a: Syntax.GroupCard, b: Syntax.GroupCard) -> Bool:
  match a:
    case Syntax.Numeric{ra}:
      match b:
        case Syntax.Numeric{rb}: range_eq(ra,rb)
        case Syntax.Xor{}: False{}
        case Syntax.Or{}: False{}
        case Syntax.Mux{}: False{}
        case Syntax.Opt{}: False{}
    case Syntax.Xor{}:
      match b:
        case Syntax.Numeric{rb}: False{}
        case Syntax.Xor{}: True{}
        case Syntax.Or{}: False{}
        case Syntax.Mux{}: False{}
        case Syntax.Opt{}: False{}
    case Syntax.Or{}:
      match b:
        case Syntax.Numeric{rb}: False{}
        case Syntax.Xor{}: False{}
        case Syntax.Or{}: True{}
        case Syntax.Mux{}: False{}
        case Syntax.Opt{}: False{}
    case Syntax.Mux{}:
      match b:
        case Syntax.Numeric{rb}: False{}
        case Syntax.Xor{}: False{}
        case Syntax.Or{}: False{}
        case Syntax.Mux{}: True{}
        case Syntax.Opt{}: False{}
    case Syntax.Opt{}:
      match b:
        case Syntax.Numeric{rb}: False{}
        case Syntax.Xor{}: False{}
        case Syntax.Or{}: False{}
        case Syntax.Mux{}: False{}
        case Syntax.Opt{}: True{}

def group_card_eq_sound(+a: Syntax.GroupCard, +b: Syntax.GroupCard, h: {group_card_eq(a,b) == True{} : Bool}) ->
    {a == b : Syntax.GroupCard}:
  match a:
    case Syntax.Numeric{ra}:
      match b:
        case Syntax.Numeric{rb}: Equal.cong(Bounds.Range,Syntax.GroupCard,r => Syntax.Numeric{r},ra,rb,range_eq_sound(ra,rb,h))
        case Syntax.Xor{}: Index.absurd({Syntax.Numeric{ra} == Syntax.Xor{} : Syntax.GroupCard},Logic.false_true(h))
        case Syntax.Or{}: Index.absurd({Syntax.Numeric{ra} == Syntax.Or{} : Syntax.GroupCard},Logic.false_true(h))
        case Syntax.Mux{}: Index.absurd({Syntax.Numeric{ra} == Syntax.Mux{} : Syntax.GroupCard},Logic.false_true(h))
        case Syntax.Opt{}: Index.absurd({Syntax.Numeric{ra} == Syntax.Opt{} : Syntax.GroupCard},Logic.false_true(h))
    case Syntax.Xor{}:
      match b:
        case Syntax.Numeric{rb}: Index.absurd({Syntax.Xor{} == Syntax.Numeric{rb} : Syntax.GroupCard},Logic.false_true(h))
        case Syntax.Xor{}: {==}
        case Syntax.Or{}: Index.absurd({Syntax.Xor{} == Syntax.Or{} : Syntax.GroupCard},Logic.false_true(h))
        case Syntax.Mux{}: Index.absurd({Syntax.Xor{} == Syntax.Mux{} : Syntax.GroupCard},Logic.false_true(h))
        case Syntax.Opt{}: Index.absurd({Syntax.Xor{} == Syntax.Opt{} : Syntax.GroupCard},Logic.false_true(h))
    case Syntax.Or{}:
      match b:
        case Syntax.Numeric{rb}: Index.absurd({Syntax.Or{} == Syntax.Numeric{rb} : Syntax.GroupCard},Logic.false_true(h))
        case Syntax.Xor{}: Index.absurd({Syntax.Or{} == Syntax.Xor{} : Syntax.GroupCard},Logic.false_true(h))
        case Syntax.Or{}: {==}
        case Syntax.Mux{}: Index.absurd({Syntax.Or{} == Syntax.Mux{} : Syntax.GroupCard},Logic.false_true(h))
        case Syntax.Opt{}: Index.absurd({Syntax.Or{} == Syntax.Opt{} : Syntax.GroupCard},Logic.false_true(h))
    case Syntax.Mux{}:
      match b:
        case Syntax.Numeric{rb}: Index.absurd({Syntax.Mux{} == Syntax.Numeric{rb} : Syntax.GroupCard},Logic.false_true(h))
        case Syntax.Xor{}: Index.absurd({Syntax.Mux{} == Syntax.Xor{} : Syntax.GroupCard},Logic.false_true(h))
        case Syntax.Or{}: Index.absurd({Syntax.Mux{} == Syntax.Or{} : Syntax.GroupCard},Logic.false_true(h))
        case Syntax.Mux{}: {==}
        case Syntax.Opt{}: Index.absurd({Syntax.Mux{} == Syntax.Opt{} : Syntax.GroupCard},Logic.false_true(h))
    case Syntax.Opt{}:
      match b:
        case Syntax.Numeric{rb}: Index.absurd({Syntax.Opt{} == Syntax.Numeric{rb} : Syntax.GroupCard},Logic.false_true(h))
        case Syntax.Xor{}: Index.absurd({Syntax.Opt{} == Syntax.Xor{} : Syntax.GroupCard},Logic.false_true(h))
        case Syntax.Or{}: Index.absurd({Syntax.Opt{} == Syntax.Or{} : Syntax.GroupCard},Logic.false_true(h))
        case Syntax.Mux{}: Index.absurd({Syntax.Opt{} == Syntax.Mux{} : Syntax.GroupCard},Logic.false_true(h))
        case Syntax.Opt{}: {==}

# Nodup from boolean check.
def not_any_not_member(+id: Context.DeclId, +xs: List<&2,Traversal.Located>,
    +hnot: {Bool.not(Lookup.any_id_eq(id,xs)) == True{} : Bool},
    mem: Lists.Member(Context.DeclId,id,Occurrence.ids(xs))) -> Empty:
  match xs:
    case []: Index.absurd(Empty,mem)
    case y <> rest:
      match mem:
        case Inl{eq}:
          Logic.false_true(Equal.trans(Bool,False{},Lookup.id_eq(id,Lookup.entry_id(y)),True{},
            Equal.sym(Bool,Lookup.id_eq(id,Lookup.entry_id(y)),False{},
              Lookup.not_or_left(Lookup.id_eq(id,Lookup.entry_id(y)),Lookup.any_id_eq(id,rest),hnot)),
            Lookup.id_eq_complete(id,Lookup.entry_id(y),eq)))
        case Inr{later}:
          not_any_not_member(id,rest,
            Lookup.not_or_right(Lookup.id_eq(id,Lookup.entry_id(y)),Lookup.any_id_eq(id,rest),hnot),later)

def nodup_of_bool(+xs: List<&2,Traversal.Located>, +h: {Lookup.is_nodup_ids(xs) == True{} : Bool}) ->
    Lists.Nodup(Context.DeclId,Occurrence.ids(xs)):
  match xs:
    case []: Unit{}
    case x <> rest:
      (mem => not_any_not_member(Lookup.entry_id(x),rest,
          Lookup.and_left(Bool.not(Lookup.any_id_eq(Lookup.entry_id(x),rest)),Lookup.is_nodup_ids(rest),h),mem),
       nodup_of_bool(rest,Lookup.and_right(Bool.not(Lookup.any_id_eq(Lookup.entry_id(x),rest)),Lookup.is_nodup_ids(rest),h)))

# BinderId Nodup from boolean check.
def binder_id_eq(+a: Context.BinderId, +b: Context.BinderId) -> Bool:
  Nat.is_eq(Context.binder_value(a),Context.binder_value(b))

def binder_id_eq_complete(+a: Context.BinderId, +b: Context.BinderId, same: {a == b : Context.BinderId}) ->
    {binder_id_eq(a,b) == True{} : Bool}:
  Facts.eq_complete(Context.binder_value(a),Context.binder_value(b),
    Equal.cong(Context.BinderId,Nat,Context.binder_value,a,b,same),
    Facts.eq_refl(Context.binder_value(a)))

def any_binder_eq(+id: Context.BinderId, xs: List<&2,Context.BinderId>) -> Bool:
  match xs:
    case []: False{}
    case y <> rest: Bool.or(binder_id_eq(id,y),any_binder_eq(id,rest))

def is_nodup_binders(+xs: List<&2,Context.BinderId>) -> Bool:
  match xs:
    case []: True{}
    case x <> rest: Bool.and(Bool.not(any_binder_eq(x,rest)),is_nodup_binders(rest))

def not_any_binder_not_member(+id: Context.BinderId, +xs: List<&2,Context.BinderId>,
    +hnot: {Bool.not(any_binder_eq(id,xs)) == True{} : Bool},
    mem: Lists.Member(Context.BinderId,id,xs)) -> Empty:
  match xs:
    case []: Index.absurd(Empty,mem)
    case y <> rest:
      match mem:
        case Inl{eq}:
          Logic.false_true(Equal.trans(Bool,False{},binder_id_eq(id,y),True{},
            Equal.sym(Bool,binder_id_eq(id,y),False{},
              Lookup.not_or_left(binder_id_eq(id,y),any_binder_eq(id,rest),hnot)),
            binder_id_eq_complete(id,y,eq)))
        case Inr{later}:
          not_any_binder_not_member(id,rest,
            Lookup.not_or_right(binder_id_eq(id,y),any_binder_eq(id,rest),hnot),later)

def nodup_binders_of_bool(+xs: List<&2,Context.BinderId>, +h: {is_nodup_binders(xs) == True{} : Bool}) ->
    Lists.Nodup(Context.BinderId,xs):
  match xs:
    case []: Unit{}
    case x <> rest:
      (mem => not_any_binder_not_member(x,rest,
          Lookup.and_left(Bool.not(any_binder_eq(x,rest)),is_nodup_binders(rest),h),mem),
       nodup_binders_of_bool(rest,Lookup.and_right(Bool.not(any_binder_eq(x,rest)),is_nodup_binders(rest),h)))

# Known from find_option.
def is_known_bool(+ast: Traversal.AST, +id: Context.DeclId) -> Bool:
  FamilyRef.present(Occurrence.At(ast),Lookup.find_option(Traversal.ast_entries(ast),id))

def known_of_find_step(+ast: Traversal.AST, +id: Context.DeclId, +o: Maybe<&2,Occurrence.At(ast)>,
    ho: {Lookup.find_option(Traversal.ast_entries(ast),id) == o : Maybe<&2,Occurrence.At(ast)>},
    hpres: {FamilyRef.present(Occurrence.At(ast),o) == True{} : Bool}) -> Occurrence.Known(ast,id):
  match o:
    case None{}: Index.absurd(Occurrence.Known(ast,id),Logic.false_true(hpres))
    case Some{i}:
      +i: Occurrence.At(ast) = i
      (i,Lookup.find_option_some_id(Traversal.ast_entries(ast),id,i,ho))

def known_of_bool(+ast: Traversal.AST, +id: Context.DeclId, h: {is_known_bool(ast,id) == True{} : Bool}) ->
    Occurrence.Known(ast,id):
  known_of_find_step(ast,id,Lookup.find_option(Traversal.ast_entries(ast),id),{==},h)

def opt_known_bool(+ast: Traversal.AST, o: Maybe<&2,Context.DeclId>) -> Bool:
  match o:
    case None{}: True{}
    case Some{id}: is_known_bool(ast,id)

def opt_known_sound(+ast: Traversal.AST, +o: Maybe<&2,Context.DeclId>, +id: Context.DeclId,
    hok: {opt_known_bool(ast,o) == True{} : Bool},
    heq: {o == Some{id} : Maybe<&2,Context.DeclId>}) -> Occurrence.Known(ast,id):
  known_of_bool(ast,id,Equal.trans(Bool,is_known_bool(ast,id),opt_known_bool(ast,o),True{},
    Equal.cong(Maybe<&2,Context.DeclId>,Bool,m => opt_known_bool(ast,m),Some{id},o,
      Equal.sym(Maybe<&2,Context.DeclId>,o,Some{id},heq)),hok))

def all_known_bool(+ast: Traversal.AST, xs: List<&2,Context.DeclId>) -> Bool:
  match xs:
    case []: True{}
    case id <> rest: Bool.and(is_known_bool(ast,id),all_known_bool(ast,rest))

def all_known_sound(+ast: Traversal.AST, +xs: List<&2,Context.DeclId>,
    +h: {all_known_bool(ast,xs) == True{} : Bool}) ->
    Lists.All(Context.DeclId,val => Occurrence.Known(ast,val),xs):
  match xs:
    case []: Unit{}
    case id <> rest:
      (known_of_bool(ast,id,Lookup.and_left(is_known_bool(ast,id),all_known_bool(ast,rest),h)),
       all_known_sound(ast,rest,Lookup.and_right(is_known_bool(ast,id),all_known_bool(ast,rest),h)))

def all_binders_known_bool(+ast: Traversal.AST, +bs: List<&2,Context.Binder>) -> Bool:
  match bs:
    case []: True{}
    case b <> rest: Bool.and(all_known_bool(ast,Context.binder_domain(b)),all_binders_known_bool(ast,rest))

def all_binders_known_sound(+ast: Traversal.AST, +bs: List<&2,Context.Binder>,
    +h: {all_binders_known_bool(ast,bs) == True{} : Bool}) ->
    Lists.All(Context.Binder,b => Lists.All(Context.DeclId,val => Occurrence.Known(ast,val),Context.binder_domain(b)),bs):
  match bs:
    case []: Unit{}
    case b <> rest:
      (all_known_sound(ast,Context.binder_domain(b),
          Lookup.and_left(all_known_bool(ast,Context.binder_domain(b)),all_binders_known_bool(ast,rest),h)),
       all_binders_known_sound(ast,rest,
          Lookup.and_right(all_known_bool(ast,Context.binder_domain(b)),all_binders_known_bool(ast,rest),h)))

# ParentFacts and SuperFacts from boolean checks.
def parent_row_ok(+child: Traversal.Located, +parents: List<&2,Traversal.Located>) -> Bool:
  match parents:
    case []: True{}
    case p <> rest:
      Bool.and(imp_bool(Facts.matches(Traversal.parent(child),Lookup.entry_id(p)),
          is_le_nat(1n+Traversal.depth(p),Traversal.depth(child))),
        parent_row_ok(child,rest))

def parent_row_sound(+child: Traversal.Located, +parents: List<&2,Traversal.Located>,
    +h: {parent_row_ok(child,parents) == True{} : Bool}) ->
    Facts.All(Traversal.Located,p => Facts.ParentCell(child,p),parents):
  match parents:
    case []: Unit{}
    case p <> rest:
      Finite.Cell{
        Facts.guard_make(Facts.matches(Traversal.parent(child),Lookup.entry_id(p)),
          Traversal.depth(p),Traversal.depth(child),
          hm => le_of_bool(1n+Traversal.depth(p),Traversal.depth(child),
            imp_sound(Facts.matches(Traversal.parent(child),Lookup.entry_id(p)),
              is_le_nat(1n+Traversal.depth(p),Traversal.depth(child)),
              Lookup.and_left(imp_bool(Facts.matches(Traversal.parent(child),Lookup.entry_id(p)),
                is_le_nat(1n+Traversal.depth(p),Traversal.depth(child))),parent_row_ok(child,rest),h),hm))),
        parent_row_sound(child,rest,
          Lookup.and_right(imp_bool(Facts.matches(Traversal.parent(child),Lookup.entry_id(p)),
            is_le_nat(1n+Traversal.depth(p),Traversal.depth(child))),parent_row_ok(child,rest),h))
      }

def parent_grid_ok(+children: List<&2,Traversal.Located>, +all_entries: List<&2,Traversal.Located>) -> Bool:
  match children:
    case []: True{}
    case d <> rest: Bool.and(parent_row_ok(d,all_entries),parent_grid_ok(rest,all_entries))

def parent_grid_sound(+children: List<&2,Traversal.Located>, +all_entries: List<&2,Traversal.Located>,
    +h: {parent_grid_ok(children,all_entries) == True{} : Bool}) ->
    Facts.All(Traversal.Located,d => Facts.All(Traversal.Located,p => Facts.ParentCell(d,p),all_entries),children):
  match children:
    case []: Unit{}
    case d <> rest:
      Finite.Cell{
        parent_row_sound(d,all_entries,Lookup.and_left(parent_row_ok(d,all_entries),parent_grid_ok(rest,all_entries),h)),
        parent_grid_sound(rest,all_entries,Lookup.and_right(parent_row_ok(d,all_entries),parent_grid_ok(rest,all_entries),h))
      }

def super_row_ok(+table: List<&2,ValRank.Entry>, +child: Traversal.Located, +supers: List<&2,Traversal.Located>) -> Bool:
  match supers:
    case []: True{}
    case s <> rest:
      Bool.and(imp_bool(Facts.matches(Syntax.super(Traversal.declaration(child)),Lookup.entry_id(s)),
          is_le_nat(1n+ValRank.value(table,Lookup.entry_id(s)),ValRank.value(table,Lookup.entry_id(child)))),
        super_row_ok(table,child,rest))

def super_row_sound(+table: List<&2,ValRank.Entry>, +child: Traversal.Located, +supers: List<&2,Traversal.Located>,
    +h: {super_row_ok(table,child,supers) == True{} : Bool}) ->
    Facts.All(Traversal.Located,s => Facts.SuperCell(table,child,s),supers):
  match supers:
    case []: Unit{}
    case s <> rest:
      Finite.Cell{
        Facts.guard_make(Facts.matches(Syntax.super(Traversal.declaration(child)),Lookup.entry_id(s)),
          ValRank.value(table,Lookup.entry_id(s)),ValRank.value(table,Lookup.entry_id(child)),
          hm => le_of_bool(1n+ValRank.value(table,Lookup.entry_id(s)),ValRank.value(table,Lookup.entry_id(child)),
            imp_sound(Facts.matches(Syntax.super(Traversal.declaration(child)),Lookup.entry_id(s)),
              is_le_nat(1n+ValRank.value(table,Lookup.entry_id(s)),ValRank.value(table,Lookup.entry_id(child))),
              Lookup.and_left(imp_bool(Facts.matches(Syntax.super(Traversal.declaration(child)),Lookup.entry_id(s)),
                is_le_nat(1n+ValRank.value(table,Lookup.entry_id(s)),ValRank.value(table,Lookup.entry_id(child)))),
                super_row_ok(table,child,rest),h),hm))),
        super_row_sound(table,child,rest,
          Lookup.and_right(imp_bool(Facts.matches(Syntax.super(Traversal.declaration(child)),Lookup.entry_id(s)),
            is_le_nat(1n+ValRank.value(table,Lookup.entry_id(s)),ValRank.value(table,Lookup.entry_id(child)))),
            super_row_ok(table,child,rest),h))
      }

def super_grid_ok(+table: List<&2,ValRank.Entry>, +children: List<&2,Traversal.Located>,
    +all_entries: List<&2,Traversal.Located>) -> Bool:
  match children:
    case []: True{}
    case d <> rest: Bool.and(super_row_ok(table,d,all_entries),super_grid_ok(table,rest,all_entries))

def super_grid_sound(+table: List<&2,ValRank.Entry>, +children: List<&2,Traversal.Located>,
    +all_entries: List<&2,Traversal.Located>,
    +h: {super_grid_ok(table,children,all_entries) == True{} : Bool}) ->
    Facts.All(Traversal.Located,d => Facts.All(Traversal.Located,s => Facts.SuperCell(table,d,s),all_entries),children):
  match children:
    case []: Unit{}
    case d <> rest:
      Finite.Cell{
        super_row_sound(table,d,all_entries,Lookup.and_left(super_row_ok(table,d,all_entries),super_grid_ok(table,rest,all_entries),h)),
        super_grid_sound(table,rest,all_entries,Lookup.and_right(super_row_ok(table,d,all_entries),super_grid_ok(table,rest,all_entries),h))
      }

# Origin, parent/super pair and per-entry checks.
def is_synth_root(o: Syntax.Origin) -> Bool:
  match o:
    case Syntax.SyntheticRoot{}: True{}
    case Syntax.Primitive{d}: False{}
    case Syntax.User{}: False{}

def is_synth_root_sound(+o: Syntax.Origin, h: {is_synth_root(o) == True{} : Bool}) ->
    {o == Syntax.SyntheticRoot{} : Syntax.Origin}:
  match o:
    case Syntax.SyntheticRoot{}: {==}
    case Syntax.Primitive{d}: Index.absurd({Syntax.Primitive{d} == Syntax.SyntheticRoot{} : Syntax.Origin},Logic.false_true(h))
    case Syntax.User{}: Index.absurd({Syntax.User{} == Syntax.SyntheticRoot{} : Syntax.Origin},Logic.false_true(h))

def is_user_origin(o: Syntax.Origin) -> Bool:
  match o:
    case Syntax.SyntheticRoot{}: False{}
    case Syntax.Primitive{d}: False{}
    case Syntax.User{}: True{}

def prim_dom_eq(a: Syntax.PrimitiveDomain, b: Syntax.PrimitiveDomain) -> Bool:
  match a:
    case Syntax.IntDomain{}:
      match b:
        case Syntax.IntDomain{}: True{}
        case Syntax.StringDomain{}: False{}
        case Syntax.BoolDomain{}: False{}
    case Syntax.StringDomain{}:
      match b:
        case Syntax.IntDomain{}: False{}
        case Syntax.StringDomain{}: True{}
        case Syntax.BoolDomain{}: False{}
    case Syntax.BoolDomain{}:
      match b:
        case Syntax.IntDomain{}: False{}
        case Syntax.StringDomain{}: False{}
        case Syntax.BoolDomain{}: True{}

def prim_dom_eq_refl(+d: Syntax.PrimitiveDomain) -> {prim_dom_eq(d,d) == True{} : Bool}:
  match d:
    case Syntax.IntDomain{}: {==}
    case Syntax.StringDomain{}: {==}
    case Syntax.BoolDomain{}: {==}

def same_prim_origin(a: Syntax.Origin, b: Syntax.Origin) -> Bool:
  match a:
    case Syntax.SyntheticRoot{}: False{}
    case Syntax.User{}: False{}
    case Syntax.Primitive{da}:
      match b:
        case Syntax.SyntheticRoot{}: False{}
        case Syntax.User{}: False{}
        case Syntax.Primitive{db}: prim_dom_eq(da,db)

def same_prim_origin_complete(+a: Syntax.Origin, +b: Syntax.Origin, +d: Syntax.PrimitiveDomain,
    ha: {a == Syntax.Primitive{d} : Syntax.Origin}, hb: {b == Syntax.Primitive{d} : Syntax.Origin}) ->
    {same_prim_origin(a,b) == True{} : Bool}:
  %Equal.sym(Syntax.Origin,a,Syntax.Primitive{d},ha) : {same_prim_origin(_,b) == True{} : Bool}
  %Equal.sym(Syntax.Origin,b,Syntax.Primitive{d},hb) : {same_prim_origin(Syntax.Primitive{d},_) == True{} : Bool}
  prim_dom_eq_refl(d)

def opt_id_eq(a: Maybe<&2,Context.DeclId>, b: Maybe<&2,Context.DeclId>) -> Bool:
  match a:
    case None{}:
      match b:
        case None{}: True{}
        case Some{y}: False{}
    case Some{x}:
      match b:
        case None{}: False{}
        case Some{y}: Lookup.id_eq(x,y)

def opt_id_eq_sound(+a: Maybe<&2,Context.DeclId>, +b: Maybe<&2,Context.DeclId>,
    h: {opt_id_eq(a,b) == True{} : Bool}) -> {a == b : Maybe<&2,Context.DeclId>}:
  match a:
    case None{}:
      match b:
        case None{}: {==}
        case Some{y}: Index.absurd({None{} == Some{y} : Maybe<&2,Context.DeclId>},Logic.false_true(h))
    case Some{x}:
      match b:
        case None{}: Index.absurd({Some{x} == None{} : Maybe<&2,Context.DeclId>},Logic.false_true(h))
        case Some{y}: Equal.cong(Context.DeclId,Maybe<&2,Context.DeclId>,z => Some{z},x,y,Lookup.id_eq_sound(x,y,h))

def pair_ok(+d: Traversal.Located, +other: Traversal.Located) -> Bool:
  +decl_d: Syntax.Declaration = Traversal.declaration(d)
  +decl_o: Syntax.Declaration = Traversal.declaration(other)
  Bool.and(
    imp_bool(Bool.and(Facts.matches(Traversal.parent(d),Lookup.entry_id(other)),Syntax.abstract(decl_d)),
      Syntax.abstract(decl_o)),
    Bool.and(
      imp_bool(same_prim_origin(Syntax.origin(decl_d),Syntax.origin(decl_o)),
        Lookup.id_eq(Lookup.entry_id(d),Lookup.entry_id(other))),
      Bool.and(
        imp_bool(Facts.matches(Syntax.super(decl_d),Lookup.entry_id(other)),
          Kinds.check(Syntax.kind(Syntax.reference(decl_d)),Syntax.kind(Syntax.reference(decl_o)))),
        imp_bool(Bool.and(Facts.matches(Syntax.super(decl_d),Lookup.entry_id(other)),
            Bool.not(CompileInput.is_none_id(Traversal.parent(other)))),
          opt_id_eq(Traversal.parent(d),Traversal.parent(other))))))

def pairs_row_ok(+d: Traversal.Located, +others: List<&2,Traversal.Located>) -> Bool:
  match others:
    case []: True{}
    case o <> rest: Bool.and(pair_ok(d,o),pairs_row_ok(d,rest))

def pairs_grid_ok(+ds: List<&2,Traversal.Located>, +all_entries: List<&2,Traversal.Located>) -> Bool:
  match ds:
    case []: True{}
    case d <> rest: Bool.and(pairs_row_ok(d,all_entries),pairs_grid_ok(rest,all_entries))

def pairs_row_at(+d: Traversal.Located, +others: List<&2,Traversal.Located>,
    +h: {pairs_row_ok(d,others) == True{} : Bool}, +j: Lists.At(Traversal.Located,others)) ->
    {pair_ok(d,Lists.get(Traversal.Located,others,j)) == True{} : Bool}:
  match others:
    case []: Index.absurd({pair_ok(d,Lists.get(Traversal.Located,[],j)) == True{} : Bool},j)
    case o <> rest:
      match j:
        case Index.ZeroIndex{}: Lookup.and_left(pair_ok(d,o),pairs_row_ok(d,rest),h)
        case Index.NextIndex{k}: pairs_row_at(d,rest,Lookup.and_right(pair_ok(d,o),pairs_row_ok(d,rest),h),k)

def pairs_grid_at(+ds: List<&2,Traversal.Located>, +all_entries: List<&2,Traversal.Located>,
    +h: {pairs_grid_ok(ds,all_entries) == True{} : Bool},
    +i: Lists.At(Traversal.Located,ds), +j: Lists.At(Traversal.Located,all_entries)) ->
    {pair_ok(Lists.get(Traversal.Located,ds,i),Lists.get(Traversal.Located,all_entries,j)) == True{} : Bool}:
  match ds:
    case []: Index.absurd({pair_ok(Lists.get(Traversal.Located,[],i),Lists.get(Traversal.Located,all_entries,j)) == True{} : Bool},i)
    case d <> rest:
      match i:
        case Index.ZeroIndex{}:
          pairs_row_at(d,all_entries,Lookup.and_left(pairs_row_ok(d,all_entries),pairs_grid_ok(rest,all_entries),h),j)
        case Index.NextIndex{k}:
          pairs_grid_at(rest,all_entries,Lookup.and_right(pairs_row_ok(d,all_entries),pairs_grid_ok(rest,all_entries),h),k,j)

def constraint_ok(+ast: Traversal.AST, +owner_id: Context.DeclId, +c: Context.Constraint) -> Bool:
  Bool.and(Lookup.id_eq(Context.constraint_context(c),owner_id),
    Bool.and(is_known_bool(ast,Context.constraint_context(c)),
      Bool.and(all_known_bool(ast,Context.constraint_scope(c)),
        Bool.and(is_nodup_binders(SyntaxResolution.binder_ids(Context.constraint_binders(c))),
          all_binders_known_bool(ast,Context.constraint_binders(c))))))

def constraints_list_ok(+ast: Traversal.AST, +owner_id: Context.DeclId, +cs: List<&2,Context.Constraint>) -> Bool:
  match cs:
    case []: True{}
    case c <> rest: Bool.and(constraint_ok(ast,owner_id,c),constraints_list_ok(ast,owner_id,rest))

def constraints_list_at(+ast: Traversal.AST, +owner_id: Context.DeclId, +cs: List<&2,Context.Constraint>,
    +h: {constraints_list_ok(ast,owner_id,cs) == True{} : Bool}, +j: Lists.At(Context.Constraint,cs)) ->
    {constraint_ok(ast,owner_id,Lists.get(Context.Constraint,cs,j)) == True{} : Bool}:
  match cs:
    case []: Index.absurd({constraint_ok(ast,owner_id,Lists.get(Context.Constraint,[],j)) == True{} : Bool},j)
    case c <> rest:
      match j:
        case Index.ZeroIndex{}: Lookup.and_left(constraint_ok(ast,owner_id,c),constraints_list_ok(ast,owner_id,rest),h)
        case Index.NextIndex{k}:
          constraints_list_at(ast,owner_id,rest,Lookup.and_right(constraint_ok(ast,owner_id,c),constraints_list_ok(ast,owner_id,rest),h),k)

def defaults_bool(+d: Syntax.Declaration, +p_decl: Maybe<&2,Syntax.Declaration>, +s_decl: Maybe<&2,Syntax.Declaration>) -> Bool:
  Bool.and(
    group_card_eq(Syntax.effective_group(Syntax.group(d)),
      Defaults.select(Syntax.GroupCard,Syntax.authored_group(Syntax.group(d)),Defaults.inherited_group(s_decl))),
    Bool.and(
      range_eq(Syntax.effective_multiplicity(Syntax.multiplicity(d)),
        Defaults.select(Bounds.Range,Syntax.authored_multiplicity(Syntax.multiplicity(d)),Defaults.parent_bounds(p_decl))),
      Lookup.bool_eq(Syntax.abstract(d),Bool.or(Syntax.authored_abstract(d),Defaults.parent_abstract(p_decl)))))

def defaults_sound(+d: Syntax.Declaration, +p_decl: Maybe<&2,Syntax.Declaration>, +s_decl: Maybe<&2,Syntax.Declaration>,
    +h: {defaults_bool(d,p_decl,s_decl) == True{} : Bool}) -> Defaults.Defaults(d,p_decl,s_decl):
  +g_chk: Bool = group_card_eq(Syntax.effective_group(Syntax.group(d)),
    Defaults.select(Syntax.GroupCard,Syntax.authored_group(Syntax.group(d)),Defaults.inherited_group(s_decl)))
  +m_chk: Bool = range_eq(Syntax.effective_multiplicity(Syntax.multiplicity(d)),
    Defaults.select(Bounds.Range,Syntax.authored_multiplicity(Syntax.multiplicity(d)),Defaults.parent_bounds(p_decl)))
  +a_chk: Bool = Lookup.bool_eq(Syntax.abstract(d),Bool.or(Syntax.authored_abstract(d),Defaults.parent_abstract(p_decl)))
  +hr1: {Bool.and(m_chk,a_chk) == True{} : Bool} = Lookup.and_right(g_chk,Bool.and(m_chk,a_chk),h)
  (group_card_eq_sound(Syntax.effective_group(Syntax.group(d)),
      Defaults.select(Syntax.GroupCard,Syntax.authored_group(Syntax.group(d)),Defaults.inherited_group(s_decl)),
      Lookup.and_left(g_chk,Bool.and(m_chk,a_chk),h)),
    (range_eq_sound(Syntax.effective_multiplicity(Syntax.multiplicity(d)),
        Defaults.select(Bounds.Range,Syntax.authored_multiplicity(Syntax.multiplicity(d)),Defaults.parent_bounds(p_decl)),
        Lookup.and_left(m_chk,a_chk,hr1)),
      Lookup.bool_eq_sound(Syntax.abstract(d),Bool.or(Syntax.authored_abstract(d),Defaults.parent_abstract(p_decl)),
        Lookup.and_right(m_chk,a_chk,hr1))))

def entry_wf_ok(+ast: Traversal.AST, +entry: Traversal.Located) -> Bool:
  +decl: Syntax.Declaration = Traversal.declaration(entry)
  +id: Context.DeclId = Syntax.id(decl)
  +root_id: Context.DeclId = Traversal.ast_root(ast)
  +p_opt: Maybe<&2,Occurrence.At(ast)> = Lookup.resolve_option(ast,Traversal.parent(entry))
  +s_opt: Maybe<&2,Occurrence.At(ast)> = Lookup.resolve_option(ast,Syntax.super(decl))
  Bool.and(Lookup.bool_eq(is_synth_root(Syntax.origin(decl)),Lookup.id_eq(id,root_id)),
    Bool.and(imp_bool(Lookup.id_eq(id,root_id),
        Bool.and(CompileInput.is_none_id(Traversal.parent(entry)),
          Bool.and(CompileInput.is_basic_syntax_ref(Syntax.reference(decl)),
            Bool.and(CompileInput.is_none_id(Syntax.super(decl)),Bool.not(Syntax.abstract(decl)))))),
      Bool.and(opt_known_bool(ast,Traversal.parent(entry)),
        Bool.and(imp_bool(Bool.and(CompileInput.is_none_id(Traversal.parent(entry)),Bool.not(Lookup.id_eq(id,root_id))),
            Syntax.abstract(decl)),
          Bool.and(opt_known_bool(ast,Syntax.target(Syntax.reference(decl))),
            Bool.and(opt_known_bool(ast,Syntax.super(decl)),
              Bool.and(valid_range_bool(Syntax.effective_multiplicity(Syntax.multiplicity(decl))),
                Bool.and(valid_range_bool(Defaults.group_range(Syntax.effective_group(Syntax.group(decl)))),
                  Bool.and(imp_bool(is_user_origin(Syntax.origin(decl)),
                      defaults_bool(decl,Occurrence.option_decl(ast,p_opt),Occurrence.option_decl(ast,s_opt))),
                    constraints_list_ok(ast,id,Syntax.constraints(decl)))))))))))

def entries_wf_ok(+ast: Traversal.AST, +xs: List<&2,Traversal.Located>) -> Bool:
  match xs:
    case []: True{}
    case e <> rest: Bool.and(entry_wf_ok(ast,e),entries_wf_ok(ast,rest))

def entries_wf_at(+ast: Traversal.AST, +xs: List<&2,Traversal.Located>,
    +h: {entries_wf_ok(ast,xs) == True{} : Bool}, +i: Lists.At(Traversal.Located,xs)) ->
    {entry_wf_ok(ast,Lists.get(Traversal.Located,xs,i)) == True{} : Bool}:
  match xs:
    case []: Index.absurd({entry_wf_ok(ast,Lists.get(Traversal.Located,[],i)) == True{} : Bool},i)
    case e <> rest:
      match i:
        case Index.ZeroIndex{}: Lookup.and_left(entry_wf_ok(ast,e),entries_wf_ok(ast,rest),h)
        case Index.NextIndex{j}: entries_wf_at(ast,rest,Lookup.and_right(entry_wf_ok(ast,e),entries_wf_ok(ast,rest),h),j)

def check_wf(+ast: Traversal.AST, +table: List<&2,ValRank.Entry>) -> Bool:
  +entries: List<&2,Traversal.Located> = Traversal.ast_entries(ast)
  Bool.and(Lookup.is_nodup_ids(entries),
    Bool.and(is_known_bool(ast,Traversal.ast_root(ast)),
      Bool.and(CompileInput.prim_shapes_ok(Traversal.ast_root(ast),entries),
        Bool.and(parent_grid_ok(entries,entries),
          Bool.and(super_grid_ok(table,entries,entries),
            Bool.and(pairs_grid_ok(entries,entries),entries_wf_ok(ast,entries)))))))

def option_eq_resolve(+ast: Traversal.AST,
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +chosen: Maybe<&2,Occurrence.At(ast)>, +raw: Maybe<&2,Context.DeclId>,
    heq: {Occurrence.option_id(ast,chosen) == raw : Maybe<&2,Context.DeclId>}) ->
    {chosen == Lookup.resolve_option(ast,raw) : Maybe<&2,Occurrence.At(ast)>}:
  match chosen:
    case None{}:
      Equal.sym(Maybe<&2,Occurrence.At(ast)>,Lookup.resolve_option(ast,raw),None{},
        Lookup.resolve_option_of_none(ast,raw,Equal.sym(Maybe<&2,Context.DeclId>,None{},raw,heq)))
    case Some{k}:
      Equal.sym(Maybe<&2,Occurrence.At(ast)>,Lookup.resolve_option(ast,raw),Some{k},
        Lookup.resolve_option_id_to_some(ast,hnodup,raw,k,Equal.sym(Maybe<&2,Context.DeclId>,Some{Lookup.source_id(ast,k)},raw,heq)))

def not_true_to_false(+b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: Index.absurd({True{} == False{} : Bool},Logic.false_true(h))

def ne_id_not_bool(+a: Context.DeclId, +b: Context.DeclId, +flag: Bool,
    hflag: {Lookup.id_eq(a,b) == flag : Bool}, neq: {a == b : Context.DeclId} -> Empty) ->
    {Bool.not(Lookup.id_eq(a,b)) == True{} : Bool}:
  match flag:
    case False{}: Equal.cong(Bool,Bool,Bool.not,Lookup.id_eq(a,b),False{},hflag)
    case True{}: Index.absurd({Bool.not(Lookup.id_eq(a,b)) == True{} : Bool},neq(Lookup.id_eq_sound(a,b,hflag)))

def ne_none_not_bool(+o: Maybe<&2,Context.DeclId>, neq: {o == None{} : Maybe<&2,Context.DeclId>} -> Empty) ->
    {Bool.not(CompileInput.is_none_id(o)) == True{} : Bool}:
  match o:
    case None{}: Index.absurd({False{} == True{} : Bool},neq({==}))
    case Some{x}: {==}

def transport_defaults(+d: Syntax.Declaration,
    +p0: Maybe<&2,Syntax.Declaration>, +p1: Maybe<&2,Syntax.Declaration>,
    +s0: Maybe<&2,Syntax.Declaration>, +s1: Maybe<&2,Syntax.Declaration>,
    ep: {p1 == p0 : Maybe<&2,Syntax.Declaration>},
    es: {s1 == s0 : Maybe<&2,Syntax.Declaration>},
    pf: Defaults.Defaults(d,p0,s0)) -> Defaults.Defaults(d,p1,s1):
  %Equal.sym(Maybe<&2,Syntax.Declaration>,p1,p0,ep) : Defaults.Defaults(d,_,s1)
  %Equal.sym(Maybe<&2,Syntax.Declaration>,s1,s0,es) : Defaults.Defaults(d,p0,_)
  pf

def well_formed_of_check(+ast: Traversal.AST, +table: List<&2,ValRank.Entry>,
    +hok: {check_wf(ast,table) == True{} : Bool}) -> WellFormed.WellFormed<ast>:
  +entries: List<&2,Traversal.Located> = Traversal.ast_entries(ast)
  +root_id: Context.DeclId = Traversal.ast_root(ast)
  +c1: Bool = Lookup.is_nodup_ids(entries)
  +c2: Bool = is_known_bool(ast,root_id)
  +c3: Bool = CompileInput.prim_shapes_ok(root_id,entries)
  +c4: Bool = parent_grid_ok(entries,entries)
  +c5: Bool = super_grid_ok(table,entries,entries)
  +c6: Bool = pairs_grid_ok(entries,entries)
  +c7: Bool = entries_wf_ok(ast,entries)
  +r1: Bool = Bool.and(c2,Bool.and(c3,Bool.and(c4,Bool.and(c5,Bool.and(c6,c7)))))
  +r2: Bool = Bool.and(c3,Bool.and(c4,Bool.and(c5,Bool.and(c6,c7))))
  +r3: Bool = Bool.and(c4,Bool.and(c5,Bool.and(c6,c7)))
  +r4: Bool = Bool.and(c5,Bool.and(c6,c7))
  +r5: Bool = Bool.and(c6,c7)
  +hnodup: {c1 == True{} : Bool} = Lookup.and_left(c1,r1,hok)
  +t1: {r1 == True{} : Bool} = Lookup.and_right(c1,r1,hok)
  +hroot_kn: {c2 == True{} : Bool} = Lookup.and_left(c2,r2,t1)
  +t2: {r2 == True{} : Bool} = Lookup.and_right(c2,r2,t1)
  +hprim: {c3 == True{} : Bool} = Lookup.and_left(c3,r3,t2)
  +t3: {r3 == True{} : Bool} = Lookup.and_right(c3,r3,t2)
  +hpgrid: {c4 == True{} : Bool} = Lookup.and_left(c4,r4,t3)
  +t4: {r4 == True{} : Bool} = Lookup.and_right(c4,r4,t3)
  +hsgrid: {c5 == True{} : Bool} = Lookup.and_left(c5,r5,t4)
  +t5: {r5 == True{} : Bool} = Lookup.and_right(c5,r5,t4)
  +hpairs: {c6 == True{} : Bool} = Lookup.and_left(c6,c7,t5)
  +hents: {c7 == True{} : Bool} = Lookup.and_right(c6,c7,t5)
  WellFormed.WellFormed{
    nodup_of_bool(entries,hnodup),
    known_of_bool(ast,root_id,hroot_kn),
    i => (
      +e: Traversal.Located = Occurrence.entry(ast,i)
      +d: Syntax.Declaration = Traversal.declaration(e)
      +he: {entry_wf_ok(ast,e) == True{} : Bool} = entries_wf_at(ast,entries,hents,i)
      +hbeq: {Lookup.bool_eq(is_synth_root(Syntax.origin(d)),Lookup.id_eq(Syntax.id(d),root_id)) == True{} : Bool} =
        Lookup.and_left(Lookup.bool_eq(is_synth_root(Syntax.origin(d)),Lookup.id_eq(Syntax.id(d),root_id)),
          Bool.and(imp_bool(Lookup.id_eq(Syntax.id(d),root_id),Bool.and(CompileInput.is_none_id(Traversal.parent(e)),Bool.and(CompileInput.is_basic_syntax_ref(Syntax.reference(d)),Bool.and(CompileInput.is_none_id(Syntax.super(d)),Bool.not(Syntax.abstract(d)))))),
            Bool.and(opt_known_bool(ast,Traversal.parent(e)),Bool.and(imp_bool(Bool.and(CompileInput.is_none_id(Traversal.parent(e)),Bool.not(Lookup.id_eq(Syntax.id(d),root_id))),Syntax.abstract(d)),Bool.and(opt_known_bool(ast,Syntax.target(Syntax.reference(d))),Bool.and(opt_known_bool(ast,Syntax.super(d)),Bool.and(valid_range_bool(Syntax.effective_multiplicity(Syntax.multiplicity(d))),Bool.and(valid_range_bool(Defaults.group_range(Syntax.effective_group(Syntax.group(d)))),Bool.and(imp_bool(is_user_origin(Syntax.origin(d)),defaults_bool(d,Occurrence.option_decl(ast,Lookup.resolve_option(ast,Traversal.parent(e))),Occurrence.option_decl(ast,Lookup.resolve_option(ast,Syntax.super(d))))),constraints_list_ok(ast,Syntax.id(d),Syntax.constraints(d)))))))))),
          he)
      +hsame_b: {is_synth_root(Syntax.origin(d)) == Lookup.id_eq(Syntax.id(d),root_id) : Bool} =
        Lookup.bool_eq_sound(is_synth_root(Syntax.origin(d)),Lookup.id_eq(Syntax.id(d),root_id),hbeq)
      (horig => Lookup.id_eq_sound(Syntax.id(d),root_id,
          Equal.trans(Bool,Lookup.id_eq(Syntax.id(d),root_id),is_synth_root(Syntax.origin(d)),True{},
            Equal.sym(Bool,is_synth_root(Syntax.origin(d)),Lookup.id_eq(Syntax.id(d),root_id),hsame_b),
            Equal.cong(Syntax.Origin,Bool,is_synth_root,Syntax.origin(d),Syntax.SyntheticRoot{},horig))),
       hid => is_synth_root_sound(Syntax.origin(d),
          Equal.trans(Bool,is_synth_root(Syntax.origin(d)),Lookup.id_eq(Syntax.id(d),root_id),True{},
            hsame_b,Lookup.id_eq_complete(Syntax.id(d),root_id,hid))))
    ),
    i => hid => (
      +e: Traversal.Located = Occurrence.entry(ast,i)
      +d: Syntax.Declaration = Traversal.declaration(e)
      +he: {entry_wf_ok(ast,e) == True{} : Bool} = entries_wf_at(ast,entries,hents,i)
      +e1: Bool = Lookup.bool_eq(is_synth_root(Syntax.origin(d)),Lookup.id_eq(Syntax.id(d),root_id))
      +body_rs: Bool = Bool.and(CompileInput.is_none_id(Traversal.parent(e)),Bool.and(CompileInput.is_basic_syntax_ref(Syntax.reference(d)),Bool.and(CompileInput.is_none_id(Syntax.super(d)),Bool.not(Syntax.abstract(d)))))
      +e2: Bool = imp_bool(Lookup.id_eq(Syntax.id(d),root_id),body_rs)
      +tail2: Bool = Bool.and(opt_known_bool(ast,Traversal.parent(e)),Bool.and(imp_bool(Bool.and(CompileInput.is_none_id(Traversal.parent(e)),Bool.not(Lookup.id_eq(Syntax.id(d),root_id))),Syntax.abstract(d)),Bool.and(opt_known_bool(ast,Syntax.target(Syntax.reference(d))),Bool.and(opt_known_bool(ast,Syntax.super(d)),Bool.and(valid_range_bool(Syntax.effective_multiplicity(Syntax.multiplicity(d))),Bool.and(valid_range_bool(Defaults.group_range(Syntax.effective_group(Syntax.group(d)))),Bool.and(imp_bool(is_user_origin(Syntax.origin(d)),defaults_bool(d,Occurrence.option_decl(ast,Lookup.resolve_option(ast,Traversal.parent(e))),Occurrence.option_decl(ast,Lookup.resolve_option(ast,Syntax.super(d))))),constraints_list_ok(ast,Syntax.id(d),Syntax.constraints(d)))))))))
      +he2: {e2 == True{} : Bool} = Lookup.and_left(e2,tail2,Lookup.and_right(e1,Bool.and(e2,tail2),he))
      +hrs: {body_rs == True{} : Bool} = imp_sound(Lookup.id_eq(Syntax.id(d),root_id),body_rs,he2,Lookup.id_eq_complete(Syntax.id(d),root_id,hid))
      +rs_t1: Bool = Bool.and(CompileInput.is_basic_syntax_ref(Syntax.reference(d)),Bool.and(CompileInput.is_none_id(Syntax.super(d)),Bool.not(Syntax.abstract(d))))
      +rs_t2: Bool = Bool.and(CompileInput.is_none_id(Syntax.super(d)),Bool.not(Syntax.abstract(d)))
      +hrs1: {rs_t1 == True{} : Bool} = Lookup.and_right(CompileInput.is_none_id(Traversal.parent(e)),rs_t1,hrs)
      +hrs2: {rs_t2 == True{} : Bool} = Lookup.and_right(CompileInput.is_basic_syntax_ref(Syntax.reference(d)),rs_t2,hrs1)
      (CompileInput.is_none_id_sound(Traversal.parent(e),Lookup.and_left(CompileInput.is_none_id(Traversal.parent(e)),rs_t1,hrs)),
        (CompileInput.is_basic_syntax_ref_sound(Syntax.reference(d),Lookup.and_left(CompileInput.is_basic_syntax_ref(Syntax.reference(d)),rs_t2,hrs1)),
          (CompileInput.is_none_id_sound(Syntax.super(d),Lookup.and_left(CompileInput.is_none_id(Syntax.super(d)),Bool.not(Syntax.abstract(d)),hrs2)),
            not_true_to_false(Syntax.abstract(d),Lookup.and_right(CompileInput.is_none_id(Syntax.super(d)),Bool.not(Syntax.abstract(d)),hrs2)))))
    ),
    i => pid => hpid => (
      +e: Traversal.Located = Occurrence.entry(ast,i)
      +d: Syntax.Declaration = Traversal.declaration(e)
      +he: {entry_wf_ok(ast,e) == True{} : Bool} = entries_wf_at(ast,entries,hents,i)
      +e1: Bool = Lookup.bool_eq(is_synth_root(Syntax.origin(d)),Lookup.id_eq(Syntax.id(d),root_id))
      +e2: Bool = imp_bool(Lookup.id_eq(Syntax.id(d),root_id),Bool.and(CompileInput.is_none_id(Traversal.parent(e)),Bool.and(CompileInput.is_basic_syntax_ref(Syntax.reference(d)),Bool.and(CompileInput.is_none_id(Syntax.super(d)),Bool.not(Syntax.abstract(d))))))
      +e3: Bool = opt_known_bool(ast,Traversal.parent(e))
      +tail3: Bool = Bool.and(imp_bool(Bool.and(CompileInput.is_none_id(Traversal.parent(e)),Bool.not(Lookup.id_eq(Syntax.id(d),root_id))),Syntax.abstract(d)),Bool.and(opt_known_bool(ast,Syntax.target(Syntax.reference(d))),Bool.and(opt_known_bool(ast,Syntax.super(d)),Bool.and(valid_range_bool(Syntax.effective_multiplicity(Syntax.multiplicity(d))),Bool.and(valid_range_bool(Defaults.group_range(Syntax.effective_group(Syntax.group(d)))),Bool.and(imp_bool(is_user_origin(Syntax.origin(d)),defaults_bool(d,Occurrence.option_decl(ast,Lookup.resolve_option(ast,Traversal.parent(e))),Occurrence.option_decl(ast,Lookup.resolve_option(ast,Syntax.super(d))))),constraints_list_ok(ast,Syntax.id(d),Syntax.constraints(d))))))))
      +he3: {e3 == True{} : Bool} = Lookup.and_left(e3,tail3,Lookup.and_right(e2,Bool.and(e3,tail3),Lookup.and_right(e1,Bool.and(e2,Bool.and(e3,tail3)),he)))
      opt_known_sound(ast,Traversal.parent(e),pid,he3,hpid)
    ),
    parent_grid_sound(entries,entries,hpgrid),
    i => hpnone => hneroot => (
      +e: Traversal.Located = Occurrence.entry(ast,i)
      +d: Syntax.Declaration = Traversal.declaration(e)
      +he: {entry_wf_ok(ast,e) == True{} : Bool} = entries_wf_at(ast,entries,hents,i)
      +e1: Bool = Lookup.bool_eq(is_synth_root(Syntax.origin(d)),Lookup.id_eq(Syntax.id(d),root_id))
      +e2: Bool = imp_bool(Lookup.id_eq(Syntax.id(d),root_id),Bool.and(CompileInput.is_none_id(Traversal.parent(e)),Bool.and(CompileInput.is_basic_syntax_ref(Syntax.reference(d)),Bool.and(CompileInput.is_none_id(Syntax.super(d)),Bool.not(Syntax.abstract(d))))))
      +e3: Bool = opt_known_bool(ast,Traversal.parent(e))
      +e4: Bool = imp_bool(Bool.and(CompileInput.is_none_id(Traversal.parent(e)),Bool.not(Lookup.id_eq(Syntax.id(d),root_id))),Syntax.abstract(d))
      +tail4: Bool = Bool.and(opt_known_bool(ast,Syntax.target(Syntax.reference(d))),Bool.and(opt_known_bool(ast,Syntax.super(d)),Bool.and(valid_range_bool(Syntax.effective_multiplicity(Syntax.multiplicity(d))),Bool.and(valid_range_bool(Defaults.group_range(Syntax.effective_group(Syntax.group(d)))),Bool.and(imp_bool(is_user_origin(Syntax.origin(d)),defaults_bool(d,Occurrence.option_decl(ast,Lookup.resolve_option(ast,Traversal.parent(e))),Occurrence.option_decl(ast,Lookup.resolve_option(ast,Syntax.super(d))))),constraints_list_ok(ast,Syntax.id(d),Syntax.constraints(d)))))))
      +he4: {e4 == True{} : Bool} = Lookup.and_left(e4,tail4,Lookup.and_right(e3,Bool.and(e4,tail4),Lookup.and_right(e2,Bool.and(e3,Bool.and(e4,tail4)),Lookup.and_right(e1,Bool.and(e2,Bool.and(e3,Bool.and(e4,tail4))),he))))
      imp_sound(Bool.and(CompileInput.is_none_id(Traversal.parent(e)),Bool.not(Lookup.id_eq(Syntax.id(d),root_id))),
        Syntax.abstract(d),he4,
        Lookup.and_join(CompileInput.is_none_id(Traversal.parent(e)),Bool.not(Lookup.id_eq(Syntax.id(d),root_id)),
          CompileInput.is_none_id_complete(Traversal.parent(e),hpnone),
          ne_id_not_bool(Syntax.id(d),root_id,Lookup.id_eq(Syntax.id(d),root_id),{==},hneroot)))
    ),
    d => p => hp_edge => habs_d => (
      +ed: Traversal.Located = Occurrence.entry(ast,d)
      +ep: Traversal.Located = Occurrence.entry(ast,p)
      +dd: Syntax.Declaration = Traversal.declaration(ed)
      +dp: Syntax.Declaration = Traversal.declaration(ep)
      +hp_ok: {pair_ok(ed,ep) == True{} : Bool} = pairs_grid_at(entries,entries,hpairs,d,p)
      +p1: Bool = imp_bool(Bool.and(Facts.matches(Traversal.parent(ed),Lookup.entry_id(ep)),Syntax.abstract(dd)),Syntax.abstract(dp))
      +pt1: Bool = Bool.and(imp_bool(same_prim_origin(Syntax.origin(dd),Syntax.origin(dp)),Lookup.id_eq(Lookup.entry_id(ed),Lookup.entry_id(ep))),Bool.and(imp_bool(Facts.matches(Syntax.super(dd),Lookup.entry_id(ep)),Kinds.check(Syntax.kind(Syntax.reference(dd)),Syntax.kind(Syntax.reference(dp)))),imp_bool(Bool.and(Facts.matches(Syntax.super(dd),Lookup.entry_id(ep)),Bool.not(CompileInput.is_none_id(Traversal.parent(ep)))),opt_id_eq(Traversal.parent(ed),Traversal.parent(ep)))))
      imp_sound(Bool.and(Facts.matches(Traversal.parent(ed),Lookup.entry_id(ep)),Syntax.abstract(dd)),
        Syntax.abstract(dp),Lookup.and_left(p1,pt1,hp_ok),
        Lookup.and_join(Facts.matches(Traversal.parent(ed),Lookup.entry_id(ep)),Syntax.abstract(dd),
          Facts.matches_complete(Traversal.parent(ed),Lookup.entry_id(ep),hp_edge),habs_d))
    ),
    i => dom => horig => CompileInput.prim_clause_at(ast,hprim,i,dom,horig),
    i => j => dom => hi => hj => (
      +ei: Traversal.Located = Occurrence.entry(ast,i)
      +ej: Traversal.Located = Occurrence.entry(ast,j)
      +di: Syntax.Declaration = Traversal.declaration(ei)
      +dj: Syntax.Declaration = Traversal.declaration(ej)
      +hp_ok: {pair_ok(ei,ej) == True{} : Bool} = pairs_grid_at(entries,entries,hpairs,i,j)
      +p1: Bool = imp_bool(Bool.and(Facts.matches(Traversal.parent(ei),Lookup.entry_id(ej)),Syntax.abstract(di)),Syntax.abstract(dj))
      +p2: Bool = imp_bool(same_prim_origin(Syntax.origin(di),Syntax.origin(dj)),Lookup.id_eq(Lookup.entry_id(ei),Lookup.entry_id(ej)))
      +pt2: Bool = Bool.and(imp_bool(Facts.matches(Syntax.super(di),Lookup.entry_id(ej)),Kinds.check(Syntax.kind(Syntax.reference(di)),Syntax.kind(Syntax.reference(dj)))),imp_bool(Bool.and(Facts.matches(Syntax.super(di),Lookup.entry_id(ej)),Bool.not(CompileInput.is_none_id(Traversal.parent(ej)))),opt_id_eq(Traversal.parent(ei),Traversal.parent(ej))))
      +hp2: {p2 == True{} : Bool} = Lookup.and_left(p2,pt2,Lookup.and_right(p1,Bool.and(p2,pt2),hp_ok))
      +hid_eq: {Lookup.entry_id(ei) == Lookup.entry_id(ej) : Context.DeclId} =
        Lookup.id_eq_sound(Lookup.entry_id(ei),Lookup.entry_id(ej),
          imp_sound(same_prim_origin(Syntax.origin(di),Syntax.origin(dj)),
            Lookup.id_eq(Lookup.entry_id(ei),Lookup.entry_id(ej)),hp2,
            same_prim_origin_complete(Syntax.origin(di),Syntax.origin(dj),dom,hi,hj)))
      Equal.cong(Occurrence.At(ast),Traversal.Located,k => Occurrence.entry(ast,k),i,j,
        Lookup.source_id_injective_cert(ast,hnodup,i,j,hid_eq))
    ),
    i => tid => htid => (
      +e: Traversal.Located = Occurrence.entry(ast,i)
      +d: Syntax.Declaration = Traversal.declaration(e)
      +he: {entry_wf_ok(ast,e) == True{} : Bool} = entries_wf_at(ast,entries,hents,i)
      +e1: Bool = Lookup.bool_eq(is_synth_root(Syntax.origin(d)),Lookup.id_eq(Syntax.id(d),root_id))
      +e2: Bool = imp_bool(Lookup.id_eq(Syntax.id(d),root_id),Bool.and(CompileInput.is_none_id(Traversal.parent(e)),Bool.and(CompileInput.is_basic_syntax_ref(Syntax.reference(d)),Bool.and(CompileInput.is_none_id(Syntax.super(d)),Bool.not(Syntax.abstract(d))))))
      +e3: Bool = opt_known_bool(ast,Traversal.parent(e))
      +e4: Bool = imp_bool(Bool.and(CompileInput.is_none_id(Traversal.parent(e)),Bool.not(Lookup.id_eq(Syntax.id(d),root_id))),Syntax.abstract(d))
      +e5: Bool = opt_known_bool(ast,Syntax.target(Syntax.reference(d)))
      +tail5: Bool = Bool.and(opt_known_bool(ast,Syntax.super(d)),Bool.and(valid_range_bool(Syntax.effective_multiplicity(Syntax.multiplicity(d))),Bool.and(valid_range_bool(Defaults.group_range(Syntax.effective_group(Syntax.group(d)))),Bool.and(imp_bool(is_user_origin(Syntax.origin(d)),defaults_bool(d,Occurrence.option_decl(ast,Lookup.resolve_option(ast,Traversal.parent(e))),Occurrence.option_decl(ast,Lookup.resolve_option(ast,Syntax.super(d))))),constraints_list_ok(ast,Syntax.id(d),Syntax.constraints(d))))))
      +he5: {e5 == True{} : Bool} = Lookup.and_left(e5,tail5,Lookup.and_right(e4,Bool.and(e5,tail5),Lookup.and_right(e3,Bool.and(e4,Bool.and(e5,tail5)),Lookup.and_right(e2,Bool.and(e3,Bool.and(e4,Bool.and(e5,tail5))),Lookup.and_right(e1,Bool.and(e2,Bool.and(e3,Bool.and(e4,Bool.and(e5,tail5)))),he)))))
      opt_known_sound(ast,Syntax.target(Syntax.reference(d)),tid,he5,htid)
    ),
    i => sid => hsid => (
      +e: Traversal.Located = Occurrence.entry(ast,i)
      +d: Syntax.Declaration = Traversal.declaration(e)
      +he: {entry_wf_ok(ast,e) == True{} : Bool} = entries_wf_at(ast,entries,hents,i)
      +e1: Bool = Lookup.bool_eq(is_synth_root(Syntax.origin(d)),Lookup.id_eq(Syntax.id(d),root_id))
      +e2: Bool = imp_bool(Lookup.id_eq(Syntax.id(d),root_id),Bool.and(CompileInput.is_none_id(Traversal.parent(e)),Bool.and(CompileInput.is_basic_syntax_ref(Syntax.reference(d)),Bool.and(CompileInput.is_none_id(Syntax.super(d)),Bool.not(Syntax.abstract(d))))))
      +e3: Bool = opt_known_bool(ast,Traversal.parent(e))
      +e4: Bool = imp_bool(Bool.and(CompileInput.is_none_id(Traversal.parent(e)),Bool.not(Lookup.id_eq(Syntax.id(d),root_id))),Syntax.abstract(d))
      +e5: Bool = opt_known_bool(ast,Syntax.target(Syntax.reference(d)))
      +e6: Bool = opt_known_bool(ast,Syntax.super(d))
      +tail6: Bool = Bool.and(valid_range_bool(Syntax.effective_multiplicity(Syntax.multiplicity(d))),Bool.and(valid_range_bool(Defaults.group_range(Syntax.effective_group(Syntax.group(d)))),Bool.and(imp_bool(is_user_origin(Syntax.origin(d)),defaults_bool(d,Occurrence.option_decl(ast,Lookup.resolve_option(ast,Traversal.parent(e))),Occurrence.option_decl(ast,Lookup.resolve_option(ast,Syntax.super(d))))),constraints_list_ok(ast,Syntax.id(d),Syntax.constraints(d)))))
      +he6: {e6 == True{} : Bool} = Lookup.and_left(e6,tail6,Lookup.and_right(e5,Bool.and(e6,tail6),Lookup.and_right(e4,Bool.and(e5,Bool.and(e6,tail6)),Lookup.and_right(e3,Bool.and(e4,Bool.and(e5,Bool.and(e6,tail6))),Lookup.and_right(e2,Bool.and(e3,Bool.and(e4,Bool.and(e5,Bool.and(e6,tail6)))),Lookup.and_right(e1,Bool.and(e2,Bool.and(e3,Bool.and(e4,Bool.and(e5,Bool.and(e6,tail6))))),he))))))
      opt_known_sound(ast,Syntax.super(d),sid,he6,hsid)
    ),
    d => s => hs_edge => (
      +ed: Traversal.Located = Occurrence.entry(ast,d)
      +es: Traversal.Located = Occurrence.entry(ast,s)
      +dd: Syntax.Declaration = Traversal.declaration(ed)
      +ds: Syntax.Declaration = Traversal.declaration(es)
      +hp_ok: {pair_ok(ed,es) == True{} : Bool} = pairs_grid_at(entries,entries,hpairs,d,s)
      +p1: Bool = imp_bool(Bool.and(Facts.matches(Traversal.parent(ed),Lookup.entry_id(es)),Syntax.abstract(dd)),Syntax.abstract(ds))
      +p2: Bool = imp_bool(same_prim_origin(Syntax.origin(dd),Syntax.origin(ds)),Lookup.id_eq(Lookup.entry_id(ed),Lookup.entry_id(es)))
      +p3: Bool = imp_bool(Facts.matches(Syntax.super(dd),Lookup.entry_id(es)),Kinds.check(Syntax.kind(Syntax.reference(dd)),Syntax.kind(Syntax.reference(ds))))
      +p4: Bool = imp_bool(Bool.and(Facts.matches(Syntax.super(dd),Lookup.entry_id(es)),Bool.not(CompileInput.is_none_id(Traversal.parent(es)))),opt_id_eq(Traversal.parent(ed),Traversal.parent(es)))
      +hp3: {p3 == True{} : Bool} = Lookup.and_left(p3,p4,Lookup.and_right(p2,Bool.and(p3,p4),Lookup.and_right(p1,Bool.and(p2,Bool.and(p3,p4)),hp_ok)))
      Kinds.sound(Syntax.kind(Syntax.reference(dd)),Syntax.kind(Syntax.reference(ds)),
        imp_sound(Facts.matches(Syntax.super(dd),Lookup.entry_id(es)),
          Kinds.check(Syntax.kind(Syntax.reference(dd)),Syntax.kind(Syntax.reference(ds))),
          hp3,Facts.matches_complete(Syntax.super(dd),Lookup.entry_id(es),hs_edge)))
    ),
    d => s => hs_edge => hsp_not_none => (
      +ed: Traversal.Located = Occurrence.entry(ast,d)
      +es: Traversal.Located = Occurrence.entry(ast,s)
      +dd: Syntax.Declaration = Traversal.declaration(ed)
      +ds: Syntax.Declaration = Traversal.declaration(es)
      +hp_ok: {pair_ok(ed,es) == True{} : Bool} = pairs_grid_at(entries,entries,hpairs,d,s)
      +p1: Bool = imp_bool(Bool.and(Facts.matches(Traversal.parent(ed),Lookup.entry_id(es)),Syntax.abstract(dd)),Syntax.abstract(ds))
      +p2: Bool = imp_bool(same_prim_origin(Syntax.origin(dd),Syntax.origin(ds)),Lookup.id_eq(Lookup.entry_id(ed),Lookup.entry_id(es)))
      +p3: Bool = imp_bool(Facts.matches(Syntax.super(dd),Lookup.entry_id(es)),Kinds.check(Syntax.kind(Syntax.reference(dd)),Syntax.kind(Syntax.reference(ds))))
      +p4: Bool = imp_bool(Bool.and(Facts.matches(Syntax.super(dd),Lookup.entry_id(es)),Bool.not(CompileInput.is_none_id(Traversal.parent(es)))),opt_id_eq(Traversal.parent(ed),Traversal.parent(es)))
      +hp4: {p4 == True{} : Bool} = Lookup.and_right(p3,p4,Lookup.and_right(p2,Bool.and(p3,p4),Lookup.and_right(p1,Bool.and(p2,Bool.and(p3,p4)),hp_ok)))
      opt_id_eq_sound(Traversal.parent(ed),Traversal.parent(es),
        imp_sound(Bool.and(Facts.matches(Syntax.super(dd),Lookup.entry_id(es)),Bool.not(CompileInput.is_none_id(Traversal.parent(es)))),
          opt_id_eq(Traversal.parent(ed),Traversal.parent(es)),hp4,
          Lookup.and_join(Facts.matches(Syntax.super(dd),Lookup.entry_id(es)),Bool.not(CompileInput.is_none_id(Traversal.parent(es))),
            Facts.matches_complete(Syntax.super(dd),Lookup.entry_id(es),hs_edge),
            ne_none_not_bool(Traversal.parent(es),hsp_not_none))))
    ),
    Facts.Ranked{table,super_grid_sound(table,entries,entries,hsgrid)},
    i => (
      +e: Traversal.Located = Occurrence.entry(ast,i)
      +d: Syntax.Declaration = Traversal.declaration(e)
      +he: {entry_wf_ok(ast,e) == True{} : Bool} = entries_wf_at(ast,entries,hents,i)
      +e1: Bool = Lookup.bool_eq(is_synth_root(Syntax.origin(d)),Lookup.id_eq(Syntax.id(d),root_id))
      +e2: Bool = imp_bool(Lookup.id_eq(Syntax.id(d),root_id),Bool.and(CompileInput.is_none_id(Traversal.parent(e)),Bool.and(CompileInput.is_basic_syntax_ref(Syntax.reference(d)),Bool.and(CompileInput.is_none_id(Syntax.super(d)),Bool.not(Syntax.abstract(d))))))
      +e3: Bool = opt_known_bool(ast,Traversal.parent(e))
      +e4: Bool = imp_bool(Bool.and(CompileInput.is_none_id(Traversal.parent(e)),Bool.not(Lookup.id_eq(Syntax.id(d),root_id))),Syntax.abstract(d))
      +e5: Bool = opt_known_bool(ast,Syntax.target(Syntax.reference(d)))
      +e6: Bool = opt_known_bool(ast,Syntax.super(d))
      +e7: Bool = valid_range_bool(Syntax.effective_multiplicity(Syntax.multiplicity(d)))
      +e8: Bool = valid_range_bool(Defaults.group_range(Syntax.effective_group(Syntax.group(d))))
      +tail8: Bool = Bool.and(imp_bool(is_user_origin(Syntax.origin(d)),defaults_bool(d,Occurrence.option_decl(ast,Lookup.resolve_option(ast,Traversal.parent(e))),Occurrence.option_decl(ast,Lookup.resolve_option(ast,Syntax.super(d))))),constraints_list_ok(ast,Syntax.id(d),Syntax.constraints(d)))
      +h78: {Bool.and(e7,Bool.and(e8,tail8)) == True{} : Bool} =
        Lookup.and_right(e6,Bool.and(e7,Bool.and(e8,tail8)),Lookup.and_right(e5,Bool.and(e6,Bool.and(e7,Bool.and(e8,tail8))),Lookup.and_right(e4,Bool.and(e5,Bool.and(e6,Bool.and(e7,Bool.and(e8,tail8)))),Lookup.and_right(e3,Bool.and(e4,Bool.and(e5,Bool.and(e6,Bool.and(e7,Bool.and(e8,tail8))))),Lookup.and_right(e2,Bool.and(e3,Bool.and(e4,Bool.and(e5,Bool.and(e6,Bool.and(e7,Bool.and(e8,tail8)))))),Lookup.and_right(e1,Bool.and(e2,Bool.and(e3,Bool.and(e4,Bool.and(e5,Bool.and(e6,Bool.and(e7,Bool.and(e8,tail8))))))),he))))))
      (valid_range_sound(Syntax.effective_multiplicity(Syntax.multiplicity(d)),Lookup.and_left(e7,Bool.and(e8,tail8),h78)),
       valid_range_sound(Defaults.group_range(Syntax.effective_group(Syntax.group(d))),Lookup.and_left(e8,tail8,Lookup.and_right(e7,Bool.and(e8,tail8),h78))))
    ),
    i => huser => p_ch => s_ch => hp_id => hs_id => (
      +e: Traversal.Located = Occurrence.entry(ast,i)
      +d: Syntax.Declaration = Traversal.declaration(e)
      +he: {entry_wf_ok(ast,e) == True{} : Bool} = entries_wf_at(ast,entries,hents,i)
      +e1: Bool = Lookup.bool_eq(is_synth_root(Syntax.origin(d)),Lookup.id_eq(Syntax.id(d),root_id))
      +e2: Bool = imp_bool(Lookup.id_eq(Syntax.id(d),root_id),Bool.and(CompileInput.is_none_id(Traversal.parent(e)),Bool.and(CompileInput.is_basic_syntax_ref(Syntax.reference(d)),Bool.and(CompileInput.is_none_id(Syntax.super(d)),Bool.not(Syntax.abstract(d))))))
      +e3: Bool = opt_known_bool(ast,Traversal.parent(e))
      +e4: Bool = imp_bool(Bool.and(CompileInput.is_none_id(Traversal.parent(e)),Bool.not(Lookup.id_eq(Syntax.id(d),root_id))),Syntax.abstract(d))
      +e5: Bool = opt_known_bool(ast,Syntax.target(Syntax.reference(d)))
      +e6: Bool = opt_known_bool(ast,Syntax.super(d))
      +e7: Bool = valid_range_bool(Syntax.effective_multiplicity(Syntax.multiplicity(d)))
      +e8: Bool = valid_range_bool(Defaults.group_range(Syntax.effective_group(Syntax.group(d))))
      +p_res: Maybe<&2,Occurrence.At(ast)> = Lookup.resolve_option(ast,Traversal.parent(e))
      +s_res: Maybe<&2,Occurrence.At(ast)> = Lookup.resolve_option(ast,Syntax.super(d))
      +e9: Bool = imp_bool(is_user_origin(Syntax.origin(d)),defaults_bool(d,Occurrence.option_decl(ast,p_res),Occurrence.option_decl(ast,s_res)))
      +e10: Bool = constraints_list_ok(ast,Syntax.id(d),Syntax.constraints(d))
      +he9: {e9 == True{} : Bool} =
        Lookup.and_left(e9,e10,Lookup.and_right(e8,Bool.and(e9,e10),Lookup.and_right(e7,Bool.and(e8,Bool.and(e9,e10)),Lookup.and_right(e6,Bool.and(e7,Bool.and(e8,Bool.and(e9,e10))),Lookup.and_right(e5,Bool.and(e6,Bool.and(e7,Bool.and(e8,Bool.and(e9,e10)))),Lookup.and_right(e4,Bool.and(e5,Bool.and(e6,Bool.and(e7,Bool.and(e8,Bool.and(e9,e10))))),Lookup.and_right(e3,Bool.and(e4,Bool.and(e5,Bool.and(e6,Bool.and(e7,Bool.and(e8,Bool.and(e9,e10)))))),Lookup.and_right(e2,Bool.and(e3,Bool.and(e4,Bool.and(e5,Bool.and(e6,Bool.and(e7,Bool.and(e8,Bool.and(e9,e10))))))),Lookup.and_right(e1,Bool.and(e2,Bool.and(e3,Bool.and(e4,Bool.and(e5,Bool.and(e6,Bool.and(e7,Bool.and(e8,Bool.and(e9,e10)))))))),he)))))))))
      +hdef_res: {defaults_bool(d,Occurrence.option_decl(ast,p_res),Occurrence.option_decl(ast,s_res)) == True{} : Bool} =
        imp_sound(is_user_origin(Syntax.origin(d)),defaults_bool(d,Occurrence.option_decl(ast,p_res),Occurrence.option_decl(ast,s_res)),
          he9,Equal.cong(Syntax.Origin,Bool,is_user_origin,Syntax.origin(d),Syntax.User{},huser))
      transport_defaults(d,
        Occurrence.option_decl(ast,p_res),Occurrence.option_decl(ast,p_ch),
        Occurrence.option_decl(ast,s_res),Occurrence.option_decl(ast,s_ch),
        Equal.cong(Maybe<&2,Occurrence.At(ast)>,Maybe<&2,Syntax.Declaration>,m => Occurrence.option_decl(ast,m),
          p_ch,p_res,option_eq_resolve(ast,hnodup,p_ch,Traversal.parent(e),hp_id)),
        Equal.cong(Maybe<&2,Occurrence.At(ast)>,Maybe<&2,Syntax.Declaration>,m => Occurrence.option_decl(ast,m),
          s_ch,s_res,option_eq_resolve(ast,hnodup,s_ch,Syntax.super(d),hs_id)),
        defaults_sound(d,Occurrence.option_decl(ast,p_res),Occurrence.option_decl(ast,s_res),hdef_res))
    ),
    i => j => (
      +e: Traversal.Located = Occurrence.entry(ast,i)
      +d: Syntax.Declaration = Traversal.declaration(e)
      +he: {entry_wf_ok(ast,e) == True{} : Bool} = entries_wf_at(ast,entries,hents,i)
      +e1: Bool = Lookup.bool_eq(is_synth_root(Syntax.origin(d)),Lookup.id_eq(Syntax.id(d),root_id))
      +e2: Bool = imp_bool(Lookup.id_eq(Syntax.id(d),root_id),Bool.and(CompileInput.is_none_id(Traversal.parent(e)),Bool.and(CompileInput.is_basic_syntax_ref(Syntax.reference(d)),Bool.and(CompileInput.is_none_id(Syntax.super(d)),Bool.not(Syntax.abstract(d))))))
      +e3: Bool = opt_known_bool(ast,Traversal.parent(e))
      +e4: Bool = imp_bool(Bool.and(CompileInput.is_none_id(Traversal.parent(e)),Bool.not(Lookup.id_eq(Syntax.id(d),root_id))),Syntax.abstract(d))
      +e5: Bool = opt_known_bool(ast,Syntax.target(Syntax.reference(d)))
      +e6: Bool = opt_known_bool(ast,Syntax.super(d))
      +e7: Bool = valid_range_bool(Syntax.effective_multiplicity(Syntax.multiplicity(d)))
      +e8: Bool = valid_range_bool(Defaults.group_range(Syntax.effective_group(Syntax.group(d))))
      +e9: Bool = imp_bool(is_user_origin(Syntax.origin(d)),defaults_bool(d,Occurrence.option_decl(ast,Lookup.resolve_option(ast,Traversal.parent(e))),Occurrence.option_decl(ast,Lookup.resolve_option(ast,Syntax.super(d)))))
      +e10: Bool = constraints_list_ok(ast,Syntax.id(d),Syntax.constraints(d))
      +he10: {e10 == True{} : Bool} =
        Lookup.and_right(e9,e10,Lookup.and_right(e8,Bool.and(e9,e10),Lookup.and_right(e7,Bool.and(e8,Bool.and(e9,e10)),Lookup.and_right(e6,Bool.and(e7,Bool.and(e8,Bool.and(e9,e10))),Lookup.and_right(e5,Bool.and(e6,Bool.and(e7,Bool.and(e8,Bool.and(e9,e10)))),Lookup.and_right(e4,Bool.and(e5,Bool.and(e6,Bool.and(e7,Bool.and(e8,Bool.and(e9,e10))))),Lookup.and_right(e3,Bool.and(e4,Bool.and(e5,Bool.and(e6,Bool.and(e7,Bool.and(e8,Bool.and(e9,e10)))))),Lookup.and_right(e2,Bool.and(e3,Bool.and(e4,Bool.and(e5,Bool.and(e6,Bool.and(e7,Bool.and(e8,Bool.and(e9,e10))))))),Lookup.and_right(e1,Bool.and(e2,Bool.and(e3,Bool.and(e4,Bool.and(e5,Bool.and(e6,Bool.and(e7,Bool.and(e8,Bool.and(e9,e10)))))))),he)))))))))
      +c: Context.Constraint = Occurrence.constraint(ast,i,j)
      +hc: {constraint_ok(ast,Syntax.id(d),c) == True{} : Bool} = constraints_list_at(ast,Syntax.id(d),Syntax.constraints(d),he10,j)
      +k1: Bool = Lookup.id_eq(Context.constraint_context(c),Syntax.id(d))
      +k2: Bool = is_known_bool(ast,Context.constraint_context(c))
      +k3: Bool = all_known_bool(ast,Context.constraint_scope(c))
      +k4: Bool = is_nodup_binders(SyntaxResolution.binder_ids(Context.constraint_binders(c)))
      +k5: Bool = all_binders_known_bool(ast,Context.constraint_binders(c))
      +kt1: {Bool.and(k2,Bool.and(k3,Bool.and(k4,k5))) == True{} : Bool} = Lookup.and_right(k1,Bool.and(k2,Bool.and(k3,Bool.and(k4,k5))),hc)
      +kt2: {Bool.and(k3,Bool.and(k4,k5)) == True{} : Bool} = Lookup.and_right(k2,Bool.and(k3,Bool.and(k4,k5)),kt1)
      +kt3: {Bool.and(k4,k5) == True{} : Bool} = Lookup.and_right(k3,Bool.and(k4,k5),kt2)
      (Lookup.id_eq_sound(Context.constraint_context(c),Syntax.id(d),Lookup.and_left(k1,Bool.and(k2,Bool.and(k3,Bool.and(k4,k5))),hc)),
        (known_of_bool(ast,Context.constraint_context(c),Lookup.and_left(k2,Bool.and(k3,Bool.and(k4,k5)),kt1)),
          (all_known_sound(ast,Context.constraint_scope(c),Lookup.and_left(k3,Bool.and(k4,k5),kt2)),
            (nodup_binders_of_bool(SyntaxResolution.binder_ids(Context.constraint_binders(c)),Lookup.and_left(k4,k5,kt3)),
              all_binders_known_sound(ast,Context.constraint_binders(c),Lookup.and_right(k4,k5,kt3))))))
    )
  }
