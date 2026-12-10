import Base
import ./Lookup.bend as Lookup
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Lists.bend as Lists
import ../syntax/Resolution.bend as SyntaxResolution
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../validity/Facts.bend as Facts
import ../validity/WellFormed.bend as WellFormed
import ../mcs_origins/Registry.bend as Registry
import ../mcs_family/Rank.bend as FamRank
import ../constraint_support/Support.bend as Support
import ../constraint_support/Resolution.bend as SupportRes
import ../constraint_support/Boundary.bend as SupportBound
import ../constraint_typing/Constraint.bend as ConstraintTyping
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../FormalCD/structure/Name.bend as Name

# SoSyM §6.2.4: occurrence-indexed constraint attachments and the Compile.Input contract.

type ConstraintId<-ast: Traversal.AST> is Data:
  ConstraintId{+owner: Occurrence.At(ast), +index: Occurrence.Constraints(ast,owner)}

def constraint_owner(-ast: Traversal.AST, q: ConstraintId<ast>) -> Occurrence.At(ast):
  match q:
    case ConstraintId{owner,index}: owner

def constraint_index(-ast: Traversal.AST, +q: ConstraintId<ast>) ->
    Occurrence.Constraints(ast,constraint_owner(ast,q)):
  match q:
    case ConstraintId{owner,index}: index

def boundary(+ast: Traversal.AST, q: ConstraintId<ast>) -> Context.Constraint:
  match q:
    case ConstraintId{owner,index}: Occurrence.constraint(ast,owner,index)

def ReservedName(-name: Name.Name) -> Type:
  &id: Registry.Id -> Name.Same(name,Registry.name(id))

def is_basic_syntax_ref(r: Syntax.Reference) -> Bool:
  match r:
    case Syntax.BasicReference{}: True{}
    case Syntax.SetReference{t}: False{}
    case Syntax.BagReference{t}: False{}

def is_basic_syntax_ref_sound(+r: Syntax.Reference, h: {is_basic_syntax_ref(r) == True{} : Bool}) ->
    {r == Syntax.BasicReference{} : Syntax.Reference}:
  match r:
    case Syntax.BasicReference{}: {==}
    case Syntax.SetReference{t}: Index.absurd({Syntax.SetReference{t} == Syntax.BasicReference{} : Syntax.Reference},Logic.false_true(h))
    case Syntax.BagReference{t}: Index.absurd({Syntax.BagReference{t} == Syntax.BasicReference{} : Syntax.Reference},Logic.false_true(h))

def is_basic_syntax_ref_complete(-r: Syntax.Reference, h: {r == Syntax.BasicReference{} : Syntax.Reference}) ->
    {is_basic_syntax_ref(r) == True{} : Bool}:
  Equal.cong(Syntax.Reference,Bool,is_basic_syntax_ref,r,Syntax.BasicReference{},h)

def is_none_id(o: Maybe<&2,Context.DeclId>) -> Bool:
  match o:
    case None{}: True{}
    case Some{t}: False{}

def is_none_id_sound(+o: Maybe<&2,Context.DeclId>, h: {is_none_id(o) == True{} : Bool}) ->
    {o == None{} : Maybe<&2,Context.DeclId>}:
  match o:
    case None{}: {==}
    case Some{t}: Index.absurd({Some{t} == None{} : Maybe<&2,Context.DeclId>},Logic.false_true(h))

def is_none_id_complete(-o: Maybe<&2,Context.DeclId>, h: {o == None{} : Maybe<&2,Context.DeclId>}) ->
    {is_none_id(o) == True{} : Bool}:
  Equal.cong(Maybe<&2,Context.DeclId>,Bool,is_none_id,o,None{},h)

def prim_domain_body(+root_id: Context.DeclId, +entry: Traversal.Located, +d: Syntax.PrimitiveDomain) -> Bool:
  Bool.and(Facts.matches(Traversal.parent(entry),root_id),
    Bool.and(is_basic_syntax_ref(Syntax.reference(Traversal.declaration(entry))),
      Bool.and(is_none_id(Syntax.super(Traversal.declaration(entry))),
        Lookup.str_eq(Name.text(Syntax.name(Traversal.declaration(entry))),Name.text(Syntax.primitive_name(d))))))

def prim_entry_origin_check(+root_id: Context.DeclId, +entry: Traversal.Located, orig: Syntax.Origin) -> Bool:
  match orig:
    case Syntax.SyntheticRoot{}: True{}
    case Syntax.User{}: True{}
    case Syntax.Primitive{d}: prim_domain_body(root_id,entry,d)

def prim_entry_ok(+root_id: Context.DeclId, +entry: Traversal.Located) -> Bool:
  prim_entry_origin_check(root_id,entry,Syntax.origin(Traversal.declaration(entry)))

def prim_shapes_ok(+root_id: Context.DeclId, +xs: List<&2,Traversal.Located>) -> Bool:
  match xs:
    case []: True{}
    case x <> rest: Bool.and(prim_entry_ok(root_id,x),prim_shapes_ok(root_id,rest))

def PrimClauseAt(+root_id: Context.DeclId, +entry: Traversal.Located, +d: Syntax.PrimitiveDomain) -> Type:
  {Traversal.parent(entry) == Some{root_id} : Maybe<&2,Context.DeclId>} &
  ({Syntax.reference(Traversal.declaration(entry)) == Syntax.BasicReference{} : Syntax.Reference} &
   ({Syntax.super(Traversal.declaration(entry)) == None{} : Maybe<&2,Context.DeclId>} &
    Name.Same(Syntax.name(Traversal.declaration(entry)),Syntax.primitive_name(d))))

def prim_clause_to_bool(+root_id: Context.DeclId, +entry: Traversal.Located, +d: Syntax.PrimitiveDomain,
    horig: {Syntax.origin(Traversal.declaration(entry)) == Syntax.Primitive{d} : Syntax.Origin},
    clause: PrimClauseAt(root_id,entry,d)) -> {prim_entry_ok(root_id,entry) == True{} : Bool}:
  match clause:
    case (hp,rest1):
      match rest1:
        case (hr,rest2):
          match rest2:
            case (hs,hn):
              +hb1: {Facts.matches(Traversal.parent(entry),root_id) == True{} : Bool} =
                Facts.matches_complete(Traversal.parent(entry),root_id,hp)
              +hb2: {is_basic_syntax_ref(Syntax.reference(Traversal.declaration(entry))) == True{} : Bool} =
                is_basic_syntax_ref_complete(Syntax.reference(Traversal.declaration(entry)),hr)
              +hb3: {is_none_id(Syntax.super(Traversal.declaration(entry))) == True{} : Bool} =
                is_none_id_complete(Syntax.super(Traversal.declaration(entry)),hs)
              +hb4: {Lookup.str_eq(Name.text(Syntax.name(Traversal.declaration(entry))),Name.text(Syntax.primitive_name(d))) == True{} : Bool} =
                Lookup.str_eq_complete(Name.text(Syntax.name(Traversal.declaration(entry))),Name.text(Syntax.primitive_name(d)),
                  hn,Lookup.str_eq_refl(Name.text(Syntax.name(Traversal.declaration(entry)))))
              +hbody: {prim_domain_body(root_id,entry,d) == True{} : Bool} =
                Lookup.and_join(Facts.matches(Traversal.parent(entry),root_id),
                  Bool.and(is_basic_syntax_ref(Syntax.reference(Traversal.declaration(entry))),
                    Bool.and(is_none_id(Syntax.super(Traversal.declaration(entry))),
                      Lookup.str_eq(Name.text(Syntax.name(Traversal.declaration(entry))),Name.text(Syntax.primitive_name(d))))),
                  hb1,
                  Lookup.and_join(is_basic_syntax_ref(Syntax.reference(Traversal.declaration(entry))),
                    Bool.and(is_none_id(Syntax.super(Traversal.declaration(entry))),
                      Lookup.str_eq(Name.text(Syntax.name(Traversal.declaration(entry))),Name.text(Syntax.primitive_name(d)))),
                    hb2,
                    Lookup.and_join(is_none_id(Syntax.super(Traversal.declaration(entry))),
                      Lookup.str_eq(Name.text(Syntax.name(Traversal.declaration(entry))),Name.text(Syntax.primitive_name(d))),
                      hb3,hb4)))
              %Equal.sym(Syntax.Origin,Syntax.origin(Traversal.declaration(entry)),Syntax.Primitive{d},horig) :
                {prim_entry_origin_check(root_id,entry,_) == True{} : Bool}
              hbody

def prim_find_step(+root_id: Context.DeclId, +x: Traversal.Located, +rest: List<&2,Traversal.Located>,
    +b: Bool, hb: {prim_entry_ok(root_id,x) == b : Bool},
    rec: Either<{prim_shapes_ok(root_id,rest) == True{} : Bool},
      (&j: Lists.At(Traversal.Located,rest) -> {prim_entry_ok(root_id,Lists.get(Traversal.Located,rest,j)) == False{} : Bool})>) ->
    Either<{prim_shapes_ok(root_id,x <> rest) == True{} : Bool},
      (&i: Lists.At(Traversal.Located,x <> rest) -> {prim_entry_ok(root_id,Lists.get(Traversal.Located,x <> rest,i)) == False{} : Bool})>:
  match b:
    case False{}: Inr{(Index.ZeroIndex{},hb)}
    case True{}:
      match rec:
        case Inl{hok}: Inl{Lookup.and_join(prim_entry_ok(root_id,x),prim_shapes_ok(root_id,rest),hb,hok)}
        case Inr{(j,hj)}: Inr{(Index.NextIndex{j},hj)}

def decide_prim_shapes(+root_id: Context.DeclId, +xs: List<&2,Traversal.Located>) ->
    Either<{prim_shapes_ok(root_id,xs) == True{} : Bool},
      (&i: Lists.At(Traversal.Located,xs) -> {prim_entry_ok(root_id,Lists.get(Traversal.Located,xs,i)) == False{} : Bool})>:
  match xs:
    case []: Inl{{==}}
    case x <> rest:
      prim_find_step(root_id,x,rest,prim_entry_ok(root_id,x),{==},decide_prim_shapes(root_id,rest))

def refute_prim_origin(+root_id: Context.DeclId, +entry: Traversal.Located, +orig: Syntax.Origin,
    +horig: {Syntax.origin(Traversal.declaration(entry)) == orig : Syntax.Origin},
    hbad: {prim_entry_ok(root_id,entry) == False{} : Bool},
    at_prim: @+d: Syntax.PrimitiveDomain ->
      {Syntax.origin(Traversal.declaration(entry)) == Syntax.Primitive{d} : Syntax.Origin} ->
      PrimClauseAt(root_id,entry,d)) -> Empty:
  match orig:
    case Syntax.SyntheticRoot{}:
      Logic.false_true(Equal.trans(Bool,False{},prim_entry_ok(root_id,entry),True{},
        Equal.sym(Bool,prim_entry_ok(root_id,entry),False{},hbad),
        Equal.cong(Syntax.Origin,Bool,o => prim_entry_origin_check(root_id,entry,o),
          Syntax.origin(Traversal.declaration(entry)),Syntax.SyntheticRoot{},horig)))
    case Syntax.User{}:
      Logic.false_true(Equal.trans(Bool,False{},prim_entry_ok(root_id,entry),True{},
        Equal.sym(Bool,prim_entry_ok(root_id,entry),False{},hbad),
        Equal.cong(Syntax.Origin,Bool,o => prim_entry_origin_check(root_id,entry,o),
          Syntax.origin(Traversal.declaration(entry)),Syntax.User{},horig)))
    case Syntax.Primitive{d}:
      Logic.false_true(Equal.trans(Bool,False{},prim_entry_ok(root_id,entry),True{},
        Equal.sym(Bool,prim_entry_ok(root_id,entry),False{},hbad),
        prim_clause_to_bool(root_id,entry,d,horig,at_prim(d,horig))))

def certify_prim_use(+ast: Traversal.AST,
    res: Either<{prim_shapes_ok(Traversal.ast_root(ast),Traversal.ast_entries(ast)) == True{} : Bool},
      (&i: Occurrence.At(ast) -> {prim_entry_ok(Traversal.ast_root(ast),Occurrence.entry(ast,i)) == False{} : Bool})>,
    prim: @+i: Occurrence.At(ast) -> @+d: Syntax.PrimitiveDomain ->
      {Syntax.origin(Occurrence.declaration(ast,i)) == Syntax.Primitive{d} : Syntax.Origin} ->
      PrimClauseAt(Traversal.ast_root(ast),Occurrence.entry(ast,i),d)) ->
    {prim_shapes_ok(Traversal.ast_root(ast),Traversal.ast_entries(ast)) == True{} : Bool}:
  match res:
    case Inl{ok}: ok
    case Inr{(bad_i,hbad)}:
      +bad_i: Occurrence.At(ast) = bad_i
      +entry: Traversal.Located = Occurrence.entry(ast,bad_i)
      Index.absurd({prim_shapes_ok(Traversal.ast_root(ast),Traversal.ast_entries(ast)) == True{} : Bool},
        refute_prim_origin(Traversal.ast_root(ast),entry,Syntax.origin(Traversal.declaration(entry)),{==},hbad,
          d => horig => prim(bad_i,d,horig)))

def certify_prim_shapes(+ast: Traversal.AST,
    prim: @+i: Occurrence.At(ast) -> @+d: Syntax.PrimitiveDomain ->
      {Syntax.origin(Occurrence.declaration(ast,i)) == Syntax.Primitive{d} : Syntax.Origin} ->
      PrimClauseAt(Traversal.ast_root(ast),Occurrence.entry(ast,i),d)) ->
    {prim_shapes_ok(Traversal.ast_root(ast),Traversal.ast_entries(ast)) == True{} : Bool}:
  certify_prim_use(ast,decide_prim_shapes(Traversal.ast_root(ast),Traversal.ast_entries(ast)),prim)

def prim_entry_at(+root_id: Context.DeclId, +xs: List<&2,Traversal.Located>,
    +hok: {prim_shapes_ok(root_id,xs) == True{} : Bool}, +i: Lists.At(Traversal.Located,xs)) ->
    {prim_entry_ok(root_id,Lists.get(Traversal.Located,xs,i)) == True{} : Bool}:
  match xs:
    case []: Index.absurd({prim_entry_ok(root_id,Lists.get(Traversal.Located,[],i)) == True{} : Bool},i)
    case x <> rest:
      match i:
        case Index.ZeroIndex{}: Lookup.and_left(prim_entry_ok(root_id,x),prim_shapes_ok(root_id,rest),hok)
        case Index.NextIndex{j}: prim_entry_at(root_id,rest,Lookup.and_right(prim_entry_ok(root_id,x),prim_shapes_ok(root_id,rest),hok),j)

def prim_clause_at(+ast: Traversal.AST,
    +hok: {prim_shapes_ok(Traversal.ast_root(ast),Traversal.ast_entries(ast)) == True{} : Bool},
    +i: Occurrence.At(ast), +d: Syntax.PrimitiveDomain,
    horig: {Syntax.origin(Occurrence.declaration(ast,i)) == Syntax.Primitive{d} : Syntax.Origin}) ->
    PrimClauseAt(Traversal.ast_root(ast),Occurrence.entry(ast,i),d):
  +root_id: Context.DeclId = Traversal.ast_root(ast)
  +entry: Traversal.Located = Occurrence.entry(ast,i)
  +h_entry: {prim_entry_ok(root_id,entry) == True{} : Bool} =
    prim_entry_at(root_id,Traversal.ast_entries(ast),hok,i)
  +h_body: {prim_domain_body(root_id,entry,d) == True{} : Bool} =
    Equal.trans(Bool,prim_domain_body(root_id,entry,d),prim_entry_ok(root_id,entry),True{},
      Equal.cong(Syntax.Origin,Bool,o => prim_entry_origin_check(root_id,entry,o),
        Syntax.Primitive{d},Syntax.origin(Traversal.declaration(entry)),
        Equal.sym(Syntax.Origin,Syntax.origin(Traversal.declaration(entry)),Syntax.Primitive{d},horig)),
      h_entry)
  +r1: Bool = Bool.and(is_basic_syntax_ref(Syntax.reference(Traversal.declaration(entry))),
    Bool.and(is_none_id(Syntax.super(Traversal.declaration(entry))),
      Lookup.str_eq(Name.text(Syntax.name(Traversal.declaration(entry))),Name.text(Syntax.primitive_name(d)))))
  +r2: Bool = Bool.and(is_none_id(Syntax.super(Traversal.declaration(entry))),
    Lookup.str_eq(Name.text(Syntax.name(Traversal.declaration(entry))),Name.text(Syntax.primitive_name(d))))
  +hb1: {Facts.matches(Traversal.parent(entry),root_id) == True{} : Bool} =
    Lookup.and_left(Facts.matches(Traversal.parent(entry),root_id),r1,h_body)
  +ht1: {r1 == True{} : Bool} =
    Lookup.and_right(Facts.matches(Traversal.parent(entry),root_id),r1,h_body)
  +hb2: {is_basic_syntax_ref(Syntax.reference(Traversal.declaration(entry))) == True{} : Bool} =
    Lookup.and_left(is_basic_syntax_ref(Syntax.reference(Traversal.declaration(entry))),r2,ht1)
  +ht2: {r2 == True{} : Bool} =
    Lookup.and_right(is_basic_syntax_ref(Syntax.reference(Traversal.declaration(entry))),r2,ht1)
  +hb3: {is_none_id(Syntax.super(Traversal.declaration(entry))) == True{} : Bool} =
    Lookup.and_left(is_none_id(Syntax.super(Traversal.declaration(entry))),
      Lookup.str_eq(Name.text(Syntax.name(Traversal.declaration(entry))),Name.text(Syntax.primitive_name(d))),ht2)
  +hb4: {Lookup.str_eq(Name.text(Syntax.name(Traversal.declaration(entry))),Name.text(Syntax.primitive_name(d))) == True{} : Bool} =
    Lookup.and_right(is_none_id(Syntax.super(Traversal.declaration(entry))),
      Lookup.str_eq(Name.text(Syntax.name(Traversal.declaration(entry))),Name.text(Syntax.primitive_name(d))),ht2)
  (Facts.matches_sound(Traversal.parent(entry),root_id,hb1),
    (is_basic_syntax_ref_sound(Syntax.reference(Traversal.declaration(entry)),hb2),
      (is_none_id_sound(Syntax.super(Traversal.declaration(entry)),hb3),
        Lookup.str_eq_sound(Name.text(Syntax.name(Traversal.declaration(entry))),Name.text(Syntax.primitive_name(d)),hb4))))

# Copyable attachment evidence for each constraint occurrence in the AST.
type Attachment<-ast: Traversal.AST, +c: Context.Constraint> is Data:
  Attachment{
    +body: ConstraintTyping.Constraint,
    +resolved: SupportRes.Resolved<ast,ConstraintTyping.constraint_support(body)>,
    +boundary: SupportBound.Boundary<ConstraintTyping.constraint_support(body),c>,
    +locals_match: {ConstraintTyping.local_keys(ConstraintTyping.constraint_support(body),
      ConstraintTyping.reverse_locals(ConstraintTyping.constraint_support(body),
        ConstraintTyping.constraint_locals(body))) ==
      ConstraintTyping.binder_keys(Context.constraint_binders(c)) :
      List<&2,Support.PairD<Context.BinderId,String>>},
    +domains: ConstraintTyping.Domains<ConstraintTyping.constraint_support(body),
      ConstraintTyping.constraint_locals(body)>,
    +positive_support: Order.LE(1n,Support.map_count(ConstraintTyping.constraint_support(body)))
  }

def EntryAttachments(+ast: Traversal.AST, +entry: Traversal.Located) -> Data:
  Facts.All(Context.Constraint,c => Attachment<ast,c>,Syntax.constraints(Traversal.declaration(entry)))

def Attachments(+ast: Traversal.AST) -> Data:
  Facts.All(Traversal.Located,d => EntryAttachments(ast,d),Traversal.ast_entries(ast))

def attachment_at(+ast: Traversal.AST, +attachments: Attachments(ast), +q: ConstraintId<ast>) ->
    Attachment<ast,boundary(ast,q)>:
  match q:
    case ConstraintId{owner,index}:
      +owner: Occurrence.At(ast) = owner
      Facts.get(Context.Constraint,Syntax.constraints(Occurrence.declaration(ast,owner)),
        c => Attachment<ast,c>,index,
        Facts.get(Traversal.Located,Traversal.ast_entries(ast),d => EntryAttachments(ast,d),owner,attachments))

def attachment_body(-ast: Traversal.AST, -c: Context.Constraint, a: Attachment<ast,c>) -> ConstraintTyping.Constraint:
  match a:
    case Attachment{body,res,bnd,lm,doms,pos}: body

def constraint_at(+ast: Traversal.AST, +attachments: Attachments(ast), +q: ConstraintId<ast>) -> ConstraintTyping.Constraint:
  attachment_body(ast,boundary(ast,q),attachment_at(ast,attachments,q))

def attachment_positive_of(-ast: Traversal.AST, -c: Context.Constraint, +a: Attachment<ast,c>) ->
    Order.LE(1n,Support.map_count(ConstraintTyping.constraint_support(attachment_body(ast,c,a)))):
  match a:
    case Attachment{body,res,bnd,lm,doms,pos}: pos

def positive_support_at(+ast: Traversal.AST, +attachments: Attachments(ast), +q: ConstraintId<ast>) ->
    Order.LE(1n,Support.map_count(ConstraintTyping.constraint_support(constraint_at(ast,attachments,q)))):
  attachment_positive_of(ast,boundary(ast,q),attachment_at(ast,attachments,q))

def attachment_to_typing_input(+ast: Traversal.AST, -c: Context.Constraint,
    valid: WellFormed.WellFormed<ast>,
    b_res: SyntaxResolution.Resolved(value => Occurrence.Known(ast,value),c),
    +a: Attachment<ast,c>) ->
    ConstraintTyping.Input<ast,attachment_body(ast,c,a),c>:
  match a:
    case Attachment{body,res,bnd,lm,doms,pos}:
      ConstraintTyping.Input{valid,res,b_res,bnd,lm,doms}

# [impl->req~clafer-compile-contract~1]
type Input<-ast: Traversal.AST> is Type:
  Input{
    ast_valid: WellFormed.WellFormed<ast>,
    root_name: @+c: Occurrence.At(ast) ->
      {Syntax.origin(Occurrence.declaration(ast,c)) == Syntax.SyntheticRoot{} : Syntax.Origin} ->
      {Name.text(Syntax.name(Occurrence.declaration(ast,c))) == "Sing" : String},
    user_names: @+c: Occurrence.At(ast) ->
      {Syntax.origin(Occurrence.declaration(ast,c)) == Syntax.User{} : Syntax.Origin} ->
      ReservedName(Syntax.name(Occurrence.declaration(ast,c))) -> Empty,
    +attachments: Attachments(ast)
  }

def input_attachments(-ast: Traversal.AST, input: Input<ast>) -> Attachments(ast):
  match input:
    case Input{ast_wf,rn,un,att}: att

def input_root_name(-ast: Traversal.AST, +c: Occurrence.At(ast),
    hr: {Syntax.origin(Occurrence.declaration(ast,c)) == Syntax.SyntheticRoot{} : Syntax.Origin},
    input: Input<ast>) ->
    {Name.text(Syntax.name(Occurrence.declaration(ast,c))) == "Sing" : String}:
  match input:
    case Input{ast_wf,rn,un,att}: rn(c,hr)

# [proof->req~clafer-compile-contract~1]
def reserved_user_rejected(+ast: Traversal.AST, +c: Occurrence.At(ast),
    hu: {Syntax.origin(Occurrence.declaration(ast,c)) == Syntax.User{} : Syntax.Origin},
    hr: ReservedName(Syntax.name(Occurrence.declaration(ast,c))),
    input: Input<ast>) -> Empty:
  match input:
    case Input{ast_wf,rn,un,att}: un(c,hu,hr)

def to_le_zero(-n: Nat, hz: {n == 0n : Nat}, pos: Order.LE(1n,n)) -> Order.LE(1n,0n):
  %hz : Order.LE(1n,_)
  pos

def le_one_zero_absurd(-n: Nat, hz: {n == 0n : Nat}, pos: Order.LE(1n,n)) -> Empty:
  Index.absurd(Empty,to_le_zero(n,hz,pos))

# [proof->req~clafer-compile-contract~1]
def zero_map_rejected(+ast: Traversal.AST, +q: ConstraintId<ast>, input: Input<ast>,
    hz: {Support.map_count(ConstraintTyping.constraint_support(
      constraint_at(ast,input_attachments(ast,input),q))) == 0n : Nat}) -> Empty:
  match input:
    case Input{ast_wf,rn,un,att}:
      le_one_zero_absurd(Support.map_count(ConstraintTyping.constraint_support(constraint_at(ast,att,q))),
        hz,positive_support_at(ast,att,q))
