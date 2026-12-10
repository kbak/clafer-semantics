import Base
import ../compile_structure/Lookup.bend as Lookup
import ../compile_structure/Input.bend as CompileInput
import ../compile_structure/Family.bend as CompileFamily
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Lists.bend as Lists
import ../syntax/Resolution.bend as SyntaxResolution
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../shape/Roles.bend as ShapeRoles
import ../shape/Slots.bend as Slots
import ../mcs_family/Reference.bend as FamilyRef
import ../mcs_family/Family.bend as Family
import ../mcs_family/Shared.bend as Shared
import ../mcs_family/Occurrence.bend as FamOcc
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/Canonical.bend as Canonical
import ../constraint_support/Support.bend as Support
import ../constraint_support/Resolution.bend as SupportRes
import ../constraint_support/Boundary.bend as SupportBound
import ../constraint_typing/Constraint.bend as ConstraintTyping
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/signature/Index.bend as Index

# SoSyM §6.2.2–§6.2.4: complete constraint support bindings into the compiled
# canonical role graph, preserving isolated vertices and repeated occurrences.

def support_at(+ast: Traversal.AST, +attachments: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>) -> Support.Support:
  ConstraintTyping.constraint_support(CompileInput.constraint_at(ast,attachments,q))

def resolved_of_att(-ast: Traversal.AST, -c: Context.Constraint,
    +a: CompileInput.Attachment<ast,c>) ->
    SupportRes.Resolved<ast,ConstraintTyping.constraint_support(CompileInput.attachment_body(ast,c,a))>:
  match a:
    case CompileInput.Attachment{body,res,bnd,lm,doms,pos}: res

def resolved_at(+ast: Traversal.AST, +attachments: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>) ->
    SupportRes.Resolved<ast,support_at(ast,attachments,q)>:
  resolved_of_att(ast,CompileInput.boundary(ast,q),CompileInput.attachment_at(ast,attachments,q))

def boundary_of_att(-ast: Traversal.AST, -c: Context.Constraint,
    +a: CompileInput.Attachment<ast,c>) ->
    SupportBound.Boundary<ConstraintTyping.constraint_support(CompileInput.attachment_body(ast,c,a)),c>:
  match a:
    case CompileInput.Attachment{body,res,bnd,lm,doms,pos}: bnd

def boundary_at(+ast: Traversal.AST, +attachments: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>) ->
    SupportBound.Boundary<support_at(ast,attachments,q),CompileInput.boundary(ast,q)>:
  boundary_of_att(ast,CompileInput.boundary(ast,q),CompileInput.attachment_at(ast,attachments,q))

# [impl->req~clafer-compile-formulas~1]
def vertex(+ast: Traversal.AST, +attachments: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>,
    +v: Support.Vertex(support_at(ast,attachments,q))) -> Occurrence.At(ast):
  +s: Support.Support = support_at(ast,attachments,q)
  +kn: SupportRes.KnownAt<ast,Support.class_id(s,v)> =
    SupportRes.class_known(ast,s,v,resolved_at(ast,attachments,q))
  Lookup.find_or(Traversal.ast_entries(ast),Support.class_id(s,v),
    SupportRes.known_at(ast,Support.class_id(s,v),kn))

# [proof->req~clafer-compile-formulas~1]
def vertex_id(+ast: Traversal.AST, +attachments: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>,
    +v: Support.Vertex(support_at(ast,attachments,q))) ->
    {Lookup.source_id(ast,vertex(ast,attachments,q,v)) ==
      Support.class_id(support_at(ast,attachments,q),v) : Context.DeclId}:
  +s: Support.Support = support_at(ast,attachments,q)
  +kn: SupportRes.KnownAt<ast,Support.class_id(s,v)> =
    SupportRes.class_known(ast,s,v,resolved_at(ast,attachments,q))
  Lookup.find_or_id(Traversal.ast_entries(ast),Support.class_id(s,v),
    SupportRes.known_at(ast,Support.class_id(s,v),kn),
    SupportRes.known_id_eq(ast,Support.class_id(s,v),kn))

def map_owner(+ast: Traversal.AST, +attachments: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>,
    +e: Support.Edge(support_at(ast,attachments,q))) -> Occurrence.At(ast):
  +s: Support.Support = support_at(ast,attachments,q)
  +kn: SupportRes.KnownAt<ast,Support.map_owner(s,e)> =
    SupportRes.map_owner_known(ast,s,e,resolved_at(ast,attachments,q))
  Lookup.find_or(Traversal.ast_entries(ast),Support.map_owner(s,e),
    SupportRes.known_at(ast,Support.map_owner(s,e),kn))

def map_owner_id(+ast: Traversal.AST, +attachments: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>,
    +e: Support.Edge(support_at(ast,attachments,q))) ->
    {Lookup.source_id(ast,map_owner(ast,attachments,q,e)) ==
      Support.map_owner(support_at(ast,attachments,q),e) : Context.DeclId}:
  +s: Support.Support = support_at(ast,attachments,q)
  +kn: SupportRes.KnownAt<ast,Support.map_owner(s,e)> =
    SupportRes.map_owner_known(ast,s,e,resolved_at(ast,attachments,q))
  Lookup.find_or_id(Traversal.ast_entries(ast),Support.map_owner(s,e),
    SupportRes.known_at(ast,Support.map_owner(s,e),kn),
    SupportRes.known_id_eq(ast,Support.map_owner(s,e),kn))

def transport_kind_endpoints(+ast: Traversal.AST, +s: Support.Support,
    -i1: Occurrence.At(ast), -i2: Occurrence.At(ast),
    +r: Support.MapRef<Support.class_count(s)>,
    same: {i1 == i2 : Occurrence.At(ast)},
    ep: SupportRes.KindEndpoints(ast,s,i1,r)) ->
    SupportRes.KindEndpoints(ast,s,i2,r):
  %same : SupportRes.KindEndpoints(ast,s,_,r)
  ep

def map_spec_from_mr(+ast: Traversal.AST,
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>,
    +e: Support.Edge(support_at(ast,attachments,q)),
    mr: SupportRes.MapResolved(ast,support_at(ast,attachments,q),e)) ->
    SupportRes.KindEndpoints(ast,support_at(ast,attachments,q),
      map_owner(ast,attachments,q,e),
      Support.map_ref(support_at(ast,attachments,q),e)):
  match mr:
    case SupportRes.MapRefResolved{at_idx,owner_eq,endpoints}:
      +s: Support.Support = support_at(ast,attachments,q)
      +at_idx: Occurrence.At(ast) = at_idx
      +owner_eq: {Lookup.source_id(ast,at_idx) == Support.ref_owner(Support.class_count(s),Support.map_ref(s,e)) : Context.DeclId} = owner_eq
      +h_same_idx: {at_idx == map_owner(ast,attachments,q,e) : Occurrence.At(ast)} =
        Lookup.source_id_injective_cert(ast,hnodup,at_idx,map_owner(ast,attachments,q,e),
          Equal.trans(Context.DeclId,Lookup.source_id(ast,at_idx),
            Support.map_owner(s,e),Lookup.source_id(ast,map_owner(ast,attachments,q,e)),
            owner_eq,
            Equal.sym(Context.DeclId,Lookup.source_id(ast,map_owner(ast,attachments,q,e)),
              Support.map_owner(s,e),map_owner_id(ast,attachments,q,e))))
      transport_kind_endpoints(ast,s,at_idx,map_owner(ast,attachments,q,e),Support.map_ref(s,e),h_same_idx,endpoints)

# Recover the unique declared owner's incidence without name aliasing or assuming an output binding.
# [proof->req~clafer-compile-formulas~1]
def map_spec(+ast: Traversal.AST,
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>,
    +e: Support.Edge(support_at(ast,attachments,q))) ->
    SupportRes.KindEndpoints(ast,support_at(ast,attachments,q),
      map_owner(ast,attachments,q,e),
      Support.map_ref(support_at(ast,attachments,q),e)):
  +s: Support.Support = support_at(ast,attachments,q)
  map_spec_from_mr(ast,hnodup,attachments,q,e,
    SupportRes.map_resolved(ast,s,e,resolved_at(ast,attachments,q)))

# Pattern-matched slot constructors so concrete values compute cleanly to Unit{} / Shared.Head{}.
def enabled_for(+b: Bool, hb: {b == True{} : Bool}) -> Slots.Enabled(b):
  match b:
    case False{}: Index.absurd(Empty,Logic.false_true(hb))
    case True{}: Unit{}

def head_selected_for(-C: Data, -lookup: C -> Family.Row<C>, -c: C,
    +m: Maybe<&2,C>, -y: C, hm: {m == Some{y} : Maybe<&2,C>}) ->
    FamOcc.Selected(C,lookup,c,m):
  match m:
    case None{}: Lookup.none_some_absurd(C,Empty,y,hm)
    case Some{s}: Shared.Head{}

def head_inclusion_source(-C: Data, -root: C, -lookup: C -> Family.Row<C>, +c: C,
    +m: Maybe<&2,C>, +y: C, hm: {m == Some{y} : Maybe<&2,C>}) ->
    {Roles.source_inclusion(C,C,root,lookup,
      x => slot => Canonical.vertex(C,root,lookup,x,slot),
      c,m,head_selected_for(C,lookup,c,m,y,hm)) == c : C}:
  match m:
    case None{}: Lookup.none_some_absurd(C,{Index.absurd(C,Lookup.none_some_absurd(C,Empty,y,hm)) == c : C},y,hm)
    case Some{s}: {==}

def head_inclusion_target(-C: Data, -root: C, -lookup: C -> Family.Row<C>, +c: C,
    +m: Maybe<&2,C>, +y: C, hm: {m == Some{y} : Maybe<&2,C>}) ->
    {Roles.target_inclusion(C,C,root,lookup,
      x => slot => Canonical.vertex(C,root,lookup,x,slot),
      c,m,head_selected_for(C,lookup,c,m,y,hm)) == y : C}:
  match m:
    case None{}: Lookup.none_some_absurd(C,{Index.absurd(C,Lookup.none_some_absurd(C,Empty,y,hm)) == y : C},y,hm)
    case Some{s}: Lookup.some_inj(C,s,y,hm)

def ref_flag_of_target(-C: Data, +r: FamilyRef.Reference<C>, +y: C,
    ht: {FamilyRef.target(C,r) == Some{y} : Maybe<&2,C>}) ->
    {ShapeRoles.reference(FamilyRef.kind(C,r)) == True{} : Bool}:
  match r:
    case FamilyRef.Basic{}:
      Lookup.none_some_absurd(C,{False{} == True{} : Bool},y,ht)
    case FamilyRef.Set{t}: {==}
    case FamilyRef.Bag{t}: {==}

def parent_present_of_some(-C: Data, +m: Maybe<&2,C>, +x: C,
    hp: {m == Some{x} : Maybe<&2,C>}) ->
    {FamilyRef.present(C,m) == True{} : Bool}:
  Equal.cong(Maybe<&2,C>,Bool,FamilyRef.present(C),m,Some{x},hp)

def get_of_some(-C: Data, +m: Maybe<&2,C>, +fallback: C, +x: C,
    hm: {m == Some{x} : Maybe<&2,C>}) ->
    {FamilyRef.get(C,m,fallback) == x : C}:
  Equal.cong(Maybe<&2,C>,C,opt => FamilyRef.get(C,opt,fallback),m,Some{x},hm)

def bound_arrow_for_ref(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>,
    +c: Occurrence.At(ast),
    +r: Support.MapRef<Support.class_count(support_at(ast,attachments,q))>,
    +spec: SupportRes.KindEndpoints(ast,support_at(ast,attachments,q),c,r)) ->
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>:
  match r:
    case Support.MapRef{owner,kind,src,dst,nm}:
      match kind:
        case Support.HeadKind{}:
          match spec:
            case Support.PairD{hp_raw,ht_raw}:
              +s: Support.Support = support_at(ast,attachments,q)
              +src: Support.Vertex(s) = src
              +x: Occurrence.At(ast) = vertex(ast,attachments,q,src)
              +hx_id: {Lookup.source_id(ast,x) == Support.class_id(s,src) : Context.DeclId} =
                vertex_id(ast,attachments,q,src)
              +hp_id: {Occurrence.parent(ast,c) == Some{Lookup.source_id(ast,x)} : Maybe<&2,Context.DeclId>} =
                Equal.trans(Maybe<&2,Context.DeclId>,Occurrence.parent(ast,c),
                  Some{Support.class_id(s,src)},Some{Lookup.source_id(ast,x)},hp_raw,
                  Equal.cong(Context.DeclId,Maybe<&2,Context.DeclId>,z => Some{z},
                    Support.class_id(s,src),Lookup.source_id(ast,x),
                    Equal.sym(Context.DeclId,Lookup.source_id(ast,x),Support.class_id(s,src),hx_id)))
              +hp: Family.ParentAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c,Some{x}) =
                CompileFamily.parent_id_to_eq(ast,root_fallback,hnodup,c,x,hp_id)
              FamOcc.Ordinary{c,Family.MapBox{Slots.HeadMap{
                enabled_for(FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),
                  parent_present_of_some(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c)),x,hp))}}}
        case Support.ParentKind{}:
          match spec:
            case Support.PairD{hs_raw,hp_raw}:
              +s: Support.Support = support_at(ast,attachments,q)
              +dst: Support.Vertex(s) = dst
              +y: Occurrence.At(ast) = vertex(ast,attachments,q,dst)
              +hy_id: {Lookup.source_id(ast,y) == Support.class_id(s,dst) : Context.DeclId} =
                vertex_id(ast,attachments,q,dst)
              +hp_id: {Occurrence.parent(ast,c) == Some{Lookup.source_id(ast,y)} : Maybe<&2,Context.DeclId>} =
                Equal.trans(Maybe<&2,Context.DeclId>,Occurrence.parent(ast,c),
                  Some{Support.class_id(s,dst)},Some{Lookup.source_id(ast,y)},hp_raw,
                  Equal.cong(Context.DeclId,Maybe<&2,Context.DeclId>,z => Some{z},
                    Support.class_id(s,dst),Lookup.source_id(ast,y),
                    Equal.sym(Context.DeclId,Lookup.source_id(ast,y),Support.class_id(s,dst),hy_id)))
              +hp: Family.ParentAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c,Some{y}) =
                CompileFamily.parent_id_to_eq(ast,root_fallback,hnodup,c,y,hp_id)
              FamOcc.Ordinary{c,Family.MapBox{Slots.ParentMap{
                enabled_for(FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),
                  parent_present_of_some(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c)),y,hp))}}}
        case Support.DereferenceKind{}:
          match spec:
            case Support.PairD{hs_raw,ht_raw}:
              +s: Support.Support = support_at(ast,attachments,q)
              +dst: Support.Vertex(s) = dst
              +y: Occurrence.At(ast) = vertex(ast,attachments,q,dst)
              +hy_id: {Lookup.source_id(ast,y) == Support.class_id(s,dst) : Context.DeclId} =
                vertex_id(ast,attachments,q,dst)
              +ht_id: {Syntax.target(Syntax.reference(Occurrence.declaration(ast,c))) == Some{Lookup.source_id(ast,y)} : Maybe<&2,Context.DeclId>} =
                Equal.trans(Maybe<&2,Context.DeclId>,Syntax.target(Syntax.reference(Occurrence.declaration(ast,c))),
                  Some{Support.class_id(s,dst)},Some{Lookup.source_id(ast,y)},ht_raw,
                  Equal.cong(Context.DeclId,Maybe<&2,Context.DeclId>,z => Some{z},
                    Support.class_id(s,dst),Lookup.source_id(ast,y),
                    Equal.sym(Context.DeclId,Lookup.source_id(ast,y),Support.class_id(s,dst),hy_id)))
              +ht: Family.TargetAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c,Some{y}) =
                CompileFamily.target_id_to_eq(ast,root_fallback,hnodup,c,y,ht_id)
              FamOcc.Ordinary{c,Family.MapBox{Slots.DereferenceMap{
                enabled_for(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c)))),
                  ref_flag_of_target(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c)),y,ht))}}}
        case Support.TargetKind{}:
          match spec:
            case Support.PairD{hp_raw,ht_raw}:
              +s: Support.Support = support_at(ast,attachments,q)
              +src: Support.Vertex(s) = src
              +dst: Support.Vertex(s) = dst
              +x: Occurrence.At(ast) = vertex(ast,attachments,q,src)
              +y: Occurrence.At(ast) = vertex(ast,attachments,q,dst)
              +hx_id: {Lookup.source_id(ast,x) == Support.class_id(s,src) : Context.DeclId} =
                vertex_id(ast,attachments,q,src)
              +hy_id: {Lookup.source_id(ast,y) == Support.class_id(s,dst) : Context.DeclId} =
                vertex_id(ast,attachments,q,dst)
              +hp_id: {Occurrence.parent(ast,c) == Some{Lookup.source_id(ast,x)} : Maybe<&2,Context.DeclId>} =
                Equal.trans(Maybe<&2,Context.DeclId>,Occurrence.parent(ast,c),
                  Some{Support.class_id(s,src)},Some{Lookup.source_id(ast,x)},hp_raw,
                  Equal.cong(Context.DeclId,Maybe<&2,Context.DeclId>,z => Some{z},
                    Support.class_id(s,src),Lookup.source_id(ast,x),
                    Equal.sym(Context.DeclId,Lookup.source_id(ast,x),Support.class_id(s,src),hx_id)))
              +hp: Family.ParentAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c,Some{x}) =
                CompileFamily.parent_id_to_eq(ast,root_fallback,hnodup,c,x,hp_id)
              +ht_id: {Syntax.target(Syntax.reference(Occurrence.declaration(ast,c))) == Some{Lookup.source_id(ast,y)} : Maybe<&2,Context.DeclId>} =
                Equal.trans(Maybe<&2,Context.DeclId>,Syntax.target(Syntax.reference(Occurrence.declaration(ast,c))),
                  Some{Support.class_id(s,dst)},Some{Lookup.source_id(ast,y)},ht_raw,
                  Equal.cong(Context.DeclId,Maybe<&2,Context.DeclId>,z => Some{z},
                    Support.class_id(s,dst),Lookup.source_id(ast,y),
                    Equal.sym(Context.DeclId,Lookup.source_id(ast,y),Support.class_id(s,dst),hy_id)))
              +ht: Family.TargetAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c,Some{y}) =
                CompileFamily.target_id_to_eq(ast,root_fallback,hnodup,c,y,ht_id)
              FamOcc.Ordinary{c,Family.MapBox{Slots.TargetMap{
                enabled_for(FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),
                  parent_present_of_some(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c)),x,hp)),
                enabled_for(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c)))),
                  ref_flag_of_target(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c)),y,ht))}}}
        case Support.InclusionKind{}:
          match spec:
            case Support.PairD{hs_raw,hsup_raw}:
              +s: Support.Support = support_at(ast,attachments,q)
              +dst: Support.Vertex(s) = dst
              +y: Occurrence.At(ast) = vertex(ast,attachments,q,dst)
              +hy_id: {Lookup.source_id(ast,y) == Support.class_id(s,dst) : Context.DeclId} =
                vertex_id(ast,attachments,q,dst)
              +hsup_id: {Syntax.super(Occurrence.declaration(ast,c)) == Some{Lookup.source_id(ast,y)} : Maybe<&2,Context.DeclId>} =
                Equal.trans(Maybe<&2,Context.DeclId>,Syntax.super(Occurrence.declaration(ast,c)),
                  Some{Support.class_id(s,dst)},Some{Lookup.source_id(ast,y)},hsup_raw,
                  Equal.cong(Context.DeclId,Maybe<&2,Context.DeclId>,z => Some{z},
                    Support.class_id(s,dst),Lookup.source_id(ast,y),
                    Equal.sym(Context.DeclId,Lookup.source_id(ast,y),Support.class_id(s,dst),hy_id)))
              +hsup: Family.SuperAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c,Some{y}) =
                CompileFamily.super_id_to_eq(ast,root_fallback,hnodup,c,y,hsup_id)
              FamOcc.Inclusion{c,FamOcc.SelectedBox{
                head_selected_for(Occurrence.At(ast),u => CompileFamily.row_at(ast,u),c,
                  Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),y,hsup)}}

# [impl->req~clafer-compile-formulas~1]
def bound_arrow(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>,
    +e: Support.Edge(support_at(ast,attachments,q))) ->
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>:
  bound_arrow_for_ref(ast,root_fallback,hnodup,attachments,q,
    map_owner(ast,attachments,q,e),
    Support.map_ref(support_at(ast,attachments,q),e),
    map_spec(ast,hnodup,attachments,q,e))

def bound_arrow_for_ref_endpoints(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>,
    +c: Occurrence.At(ast),
    +r: Support.MapRef<Support.class_count(support_at(ast,attachments,q))>,
    +spec: SupportRes.KindEndpoints(ast,support_at(ast,attachments,q),c,r)) ->
    ({Roles.source_function(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.root_at(ast,root_fallback),u => CompileFamily.row_at(ast,u),
        u => slot => Canonical.vertex(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),
          w => CompileFamily.row_at(ast,w),u,slot),
        bound_arrow_for_ref(ast,root_fallback,hnodup,attachments,q,c,r,spec)) ==
      vertex(ast,attachments,q,Support.ref_source(Support.class_count(support_at(ast,attachments,q)),r)) :
      Occurrence.At(ast)} &
     {Roles.target_function(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.root_at(ast,root_fallback),u => CompileFamily.row_at(ast,u),
        u => slot => Canonical.vertex(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),
          w => CompileFamily.row_at(ast,w),u,slot),
        bound_arrow_for_ref(ast,root_fallback,hnodup,attachments,q,c,r,spec)) ==
      vertex(ast,attachments,q,Support.ref_target(Support.class_count(support_at(ast,attachments,q)),r)) :
      Occurrence.At(ast)}):
  match r:
    case Support.MapRef{owner,kind,src,dst,nm}:
      match kind:
        case Support.HeadKind{}:
          match spec:
            case Support.PairD{hp_raw,ht_raw}:
              +s: Support.Support = support_at(ast,attachments,q)
              +src: Support.Vertex(s) = src
              +dst: Support.Vertex(s) = dst
              +x: Occurrence.At(ast) = vertex(ast,attachments,q,src)
              +y: Occurrence.At(ast) = vertex(ast,attachments,q,dst)
              +hx_id: {Lookup.source_id(ast,x) == Support.class_id(s,src) : Context.DeclId} =
                vertex_id(ast,attachments,q,src)
              +hy_id: {Lookup.source_id(ast,y) == Support.class_id(s,dst) : Context.DeclId} =
                vertex_id(ast,attachments,q,dst)
              +hp_id: {Occurrence.parent(ast,c) == Some{Lookup.source_id(ast,x)} : Maybe<&2,Context.DeclId>} =
                Equal.trans(Maybe<&2,Context.DeclId>,Occurrence.parent(ast,c),
                  Some{Support.class_id(s,src)},Some{Lookup.source_id(ast,x)},hp_raw,
                  Equal.cong(Context.DeclId,Maybe<&2,Context.DeclId>,z => Some{z},
                    Support.class_id(s,src),Lookup.source_id(ast,x),
                    Equal.sym(Context.DeclId,Lookup.source_id(ast,x),Support.class_id(s,src),hx_id)))
              +hp: Family.ParentAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c,Some{x}) =
                CompileFamily.parent_id_to_eq(ast,root_fallback,hnodup,c,x,hp_id)
              +hcy: {c == y : Occurrence.At(ast)} =
                Lookup.source_id_injective_cert(ast,hnodup,c,y,
                  Equal.trans(Context.DeclId,Lookup.source_id(ast,c),
                    Support.class_id(s,dst),Lookup.source_id(ast,y),ht_raw,
                    Equal.sym(Context.DeclId,Lookup.source_id(ast,y),Support.class_id(s,dst),hy_id)))
              (get_of_some(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c)),c,x,hp),
               hcy)
        case Support.ParentKind{}:
          match spec:
            case Support.PairD{hs_raw,hp_raw}:
              +s: Support.Support = support_at(ast,attachments,q)
              +src: Support.Vertex(s) = src
              +dst: Support.Vertex(s) = dst
              +x: Occurrence.At(ast) = vertex(ast,attachments,q,src)
              +y: Occurrence.At(ast) = vertex(ast,attachments,q,dst)
              +hx_id: {Lookup.source_id(ast,x) == Support.class_id(s,src) : Context.DeclId} =
                vertex_id(ast,attachments,q,src)
              +hy_id: {Lookup.source_id(ast,y) == Support.class_id(s,dst) : Context.DeclId} =
                vertex_id(ast,attachments,q,dst)
              +hcx: {c == x : Occurrence.At(ast)} =
                Lookup.source_id_injective_cert(ast,hnodup,c,x,
                  Equal.trans(Context.DeclId,Lookup.source_id(ast,c),
                    Support.class_id(s,src),Lookup.source_id(ast,x),hs_raw,
                    Equal.sym(Context.DeclId,Lookup.source_id(ast,x),Support.class_id(s,src),hx_id)))
              +hp_id: {Occurrence.parent(ast,c) == Some{Lookup.source_id(ast,y)} : Maybe<&2,Context.DeclId>} =
                Equal.trans(Maybe<&2,Context.DeclId>,Occurrence.parent(ast,c),
                  Some{Support.class_id(s,dst)},Some{Lookup.source_id(ast,y)},hp_raw,
                  Equal.cong(Context.DeclId,Maybe<&2,Context.DeclId>,z => Some{z},
                    Support.class_id(s,dst),Lookup.source_id(ast,y),
                    Equal.sym(Context.DeclId,Lookup.source_id(ast,y),Support.class_id(s,dst),hy_id)))
              +hp: Family.ParentAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c,Some{y}) =
                CompileFamily.parent_id_to_eq(ast,root_fallback,hnodup,c,y,hp_id)
              (hcx,
               get_of_some(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c)),c,y,hp))
        case Support.DereferenceKind{}:
          match spec:
            case Support.PairD{hs_raw,ht_raw}:
              +s: Support.Support = support_at(ast,attachments,q)
              +src: Support.Vertex(s) = src
              +dst: Support.Vertex(s) = dst
              +x: Occurrence.At(ast) = vertex(ast,attachments,q,src)
              +y: Occurrence.At(ast) = vertex(ast,attachments,q,dst)
              +hx_id: {Lookup.source_id(ast,x) == Support.class_id(s,src) : Context.DeclId} =
                vertex_id(ast,attachments,q,src)
              +hy_id: {Lookup.source_id(ast,y) == Support.class_id(s,dst) : Context.DeclId} =
                vertex_id(ast,attachments,q,dst)
              +hcx: {c == x : Occurrence.At(ast)} =
                Lookup.source_id_injective_cert(ast,hnodup,c,x,
                  Equal.trans(Context.DeclId,Lookup.source_id(ast,c),
                    Support.class_id(s,src),Lookup.source_id(ast,x),hs_raw,
                    Equal.sym(Context.DeclId,Lookup.source_id(ast,x),Support.class_id(s,src),hx_id)))
              +ht_id: {Syntax.target(Syntax.reference(Occurrence.declaration(ast,c))) == Some{Lookup.source_id(ast,y)} : Maybe<&2,Context.DeclId>} =
                Equal.trans(Maybe<&2,Context.DeclId>,Syntax.target(Syntax.reference(Occurrence.declaration(ast,c))),
                  Some{Support.class_id(s,dst)},Some{Lookup.source_id(ast,y)},ht_raw,
                  Equal.cong(Context.DeclId,Maybe<&2,Context.DeclId>,z => Some{z},
                    Support.class_id(s,dst),Lookup.source_id(ast,y),
                    Equal.sym(Context.DeclId,Lookup.source_id(ast,y),Support.class_id(s,dst),hy_id)))
              +ht: Family.TargetAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c,Some{y}) =
                CompileFamily.target_id_to_eq(ast,root_fallback,hnodup,c,y,ht_id)
              (hcx,
               get_of_some(Occurrence.At(ast),
                 FamilyRef.target(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c))),
                 c,y,ht))
        case Support.TargetKind{}:
          match spec:
            case Support.PairD{hp_raw,ht_raw}:
              +s: Support.Support = support_at(ast,attachments,q)
              +src: Support.Vertex(s) = src
              +dst: Support.Vertex(s) = dst
              +x: Occurrence.At(ast) = vertex(ast,attachments,q,src)
              +y: Occurrence.At(ast) = vertex(ast,attachments,q,dst)
              +hx_id: {Lookup.source_id(ast,x) == Support.class_id(s,src) : Context.DeclId} =
                vertex_id(ast,attachments,q,src)
              +hy_id: {Lookup.source_id(ast,y) == Support.class_id(s,dst) : Context.DeclId} =
                vertex_id(ast,attachments,q,dst)
              +hp_id: {Occurrence.parent(ast,c) == Some{Lookup.source_id(ast,x)} : Maybe<&2,Context.DeclId>} =
                Equal.trans(Maybe<&2,Context.DeclId>,Occurrence.parent(ast,c),
                  Some{Support.class_id(s,src)},Some{Lookup.source_id(ast,x)},hp_raw,
                  Equal.cong(Context.DeclId,Maybe<&2,Context.DeclId>,z => Some{z},
                    Support.class_id(s,src),Lookup.source_id(ast,x),
                    Equal.sym(Context.DeclId,Lookup.source_id(ast,x),Support.class_id(s,src),hx_id)))
              +hp: Family.ParentAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c,Some{x}) =
                CompileFamily.parent_id_to_eq(ast,root_fallback,hnodup,c,x,hp_id)
              +ht_id: {Syntax.target(Syntax.reference(Occurrence.declaration(ast,c))) == Some{Lookup.source_id(ast,y)} : Maybe<&2,Context.DeclId>} =
                Equal.trans(Maybe<&2,Context.DeclId>,Syntax.target(Syntax.reference(Occurrence.declaration(ast,c))),
                  Some{Support.class_id(s,dst)},Some{Lookup.source_id(ast,y)},ht_raw,
                  Equal.cong(Context.DeclId,Maybe<&2,Context.DeclId>,z => Some{z},
                    Support.class_id(s,dst),Lookup.source_id(ast,y),
                    Equal.sym(Context.DeclId,Lookup.source_id(ast,y),Support.class_id(s,dst),hy_id)))
              +ht: Family.TargetAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c,Some{y}) =
                CompileFamily.target_id_to_eq(ast,root_fallback,hnodup,c,y,ht_id)
              (get_of_some(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c)),c,x,hp),
               get_of_some(Occurrence.At(ast),
                 FamilyRef.target(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c))),
                 c,y,ht))
        case Support.InclusionKind{}:
          match spec:
            case Support.PairD{hs_raw,hsup_raw}:
              +s: Support.Support = support_at(ast,attachments,q)
              +src: Support.Vertex(s) = src
              +dst: Support.Vertex(s) = dst
              +x: Occurrence.At(ast) = vertex(ast,attachments,q,src)
              +y: Occurrence.At(ast) = vertex(ast,attachments,q,dst)
              +hx_id: {Lookup.source_id(ast,x) == Support.class_id(s,src) : Context.DeclId} =
                vertex_id(ast,attachments,q,src)
              +hy_id: {Lookup.source_id(ast,y) == Support.class_id(s,dst) : Context.DeclId} =
                vertex_id(ast,attachments,q,dst)
              +hcx: {c == x : Occurrence.At(ast)} =
                Lookup.source_id_injective_cert(ast,hnodup,c,x,
                  Equal.trans(Context.DeclId,Lookup.source_id(ast,c),
                    Support.class_id(s,src),Lookup.source_id(ast,x),hs_raw,
                    Equal.sym(Context.DeclId,Lookup.source_id(ast,x),Support.class_id(s,src),hx_id)))
              +hsup_id: {Syntax.super(Occurrence.declaration(ast,c)) == Some{Lookup.source_id(ast,y)} : Maybe<&2,Context.DeclId>} =
                Equal.trans(Maybe<&2,Context.DeclId>,Syntax.super(Occurrence.declaration(ast,c)),
                  Some{Support.class_id(s,dst)},Some{Lookup.source_id(ast,y)},hsup_raw,
                  Equal.cong(Context.DeclId,Maybe<&2,Context.DeclId>,z => Some{z},
                    Support.class_id(s,dst),Lookup.source_id(ast,y),
                    Equal.sym(Context.DeclId,Lookup.source_id(ast,y),Support.class_id(s,dst),hy_id)))
              +hsup: Family.SuperAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c,Some{y}) =
                CompileFamily.super_id_to_eq(ast,root_fallback,hnodup,c,y,hsup_id)
              (Equal.trans(Occurrence.At(ast),
                 Roles.source_inclusion(Occurrence.At(ast),Occurrence.At(ast),
                   CompileFamily.root_at(ast,root_fallback),u => CompileFamily.row_at(ast,u),
                   u => slot => Canonical.vertex(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),
                     w => CompileFamily.row_at(ast,w),u,slot),
                   c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),
                   head_selected_for(Occurrence.At(ast),u => CompileFamily.row_at(ast,u),c,
                     Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),y,hsup)),
                 c,x,
                 head_inclusion_source(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),
                   u => CompileFamily.row_at(ast,u),c,
                   Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),y,hsup),
                 hcx),
               head_inclusion_target(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),
                 u => CompileFamily.row_at(ast,u),c,
                 Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),y,hsup))

# [impl->req~clafer-compile-formulas~1]
def binding_code(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>) ->
    Graph.Code<Support.Vertex(support_at(ast,attachments,q)),
      Support.Edge(support_at(ast,attachments,q)),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>:
  Graph.Code{
    Fn.Code{v => vertex(ast,attachments,q,v)},
    Fn.Code{e => bound_arrow(ast,root_fallback,hnodup,attachments,q,e)}
  }

# [proof->req~clafer-compile-formulas~1]
def binding_valid(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>) ->
    Graph.Valid(Support.Vertex(support_at(ast,attachments,q)),
      Support.Edge(support_at(ast,attachments,q)),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Support.shape(support_at(ast,attachments,q)),
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,root_fallback),
        CompileFamily.roles_code(ast,root_fallback)),
      binding_code(ast,root_fallback,hnodup,attachments,q)):
  (v => (vertex(ast,attachments,q,v),{==}),
   e => (bound_arrow(ast,root_fallback,hnodup,attachments,q,e),
     ({==},
      bound_arrow_for_ref_endpoints(ast,root_fallback,hnodup,attachments,q,
        map_owner(ast,attachments,q,e),
        Support.map_ref(support_at(ast,attachments,q),e),
        map_spec(ast,hnodup,attachments,q,e)))))

# [proof->req~clafer-compile-formulas~1]
def binding_vertices(+ast: Traversal.AST, +attachments: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>,
    +v: Support.Vertex(support_at(ast,attachments,q))) ->
    {Lookup.source_id(ast,vertex(ast,attachments,q,v)) ==
      Support.class_id(support_at(ast,attachments,q),v) : Context.DeclId}:
  vertex_id(ast,attachments,q,v)

# [proof->req~clafer-compile-formulas~1]
def binding_maps(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>,
    +e: Support.Edge(support_at(ast,attachments,q))) ->
    Fn.At(Support.Edge(support_at(ast,attachments,q)),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Graph.edge_code(Support.Vertex(support_at(ast,attachments,q)),
        Support.Edge(support_at(ast,attachments,q)),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        binding_code(ast,root_fallback,hnodup,attachments,q)),
      e,bound_arrow(ast,root_fallback,hnodup,attachments,q,e)):
  {==}

def first_of_pair(-A: Type, -B: Type, pair: A & B) -> A:
  match pair:
    case (a,b): a

# [proof->req~clafer-compile-formulas~1]
def binding_context(+ast: Traversal.AST,
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>,
    ctx_resolved: {Context.constraint_context(CompileInput.boundary(ast,q)) ==
      Lookup.source_id(ast,CompileInput.constraint_owner(ast,q)) : Context.DeclId}) ->
    {vertex(ast,attachments,q,Support.context(support_at(ast,attachments,q))) ==
      CompileInput.constraint_owner(ast,q) : Occurrence.At(ast)}:
  +s: Support.Support = support_at(ast,attachments,q)
  +hvid: {Lookup.source_id(ast,vertex(ast,attachments,q,Support.context(s))) ==
    Support.class_id(s,Support.context(s)) : Context.DeclId} =
    vertex_id(ast,attachments,q,Support.context(s))
  +hbnd: {Support.class_id(s,Support.context(s)) ==
    Context.constraint_context(CompileInput.boundary(ast,q)) : Context.DeclId} =
    SupportBound.context_eq(s,CompileInput.boundary(ast,q),boundary_at(ast,attachments,q))
  Lookup.source_id_injective_cert(ast,hnodup,
    vertex(ast,attachments,q,Support.context(s)),
    CompileInput.constraint_owner(ast,q),
    Equal.trans(Context.DeclId,
      Lookup.source_id(ast,vertex(ast,attachments,q,Support.context(s))),
      Support.class_id(s,Support.context(s)),
      Lookup.source_id(ast,CompileInput.constraint_owner(ast,q)),
      hvid,
      Equal.trans(Context.DeclId,
        Support.class_id(s,Support.context(s)),
        Context.constraint_context(CompileInput.boundary(ast,q)),
        Lookup.source_id(ast,CompileInput.constraint_owner(ast,q)),
        hbnd,ctx_resolved)))
