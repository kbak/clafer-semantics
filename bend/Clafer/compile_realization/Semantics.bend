import Base
import ./Fan.bend as Fan
import ./Bank.bend as Bank
import ../inherited_realization/Core.bend as InhCore
import ../inherited_realization/Local.bend as InhLocal
import ../compile_groups/Support.bend as GroupSupport
import ../compile_groups/Groups.bend as Groups
import ../compile_groups/Semantics.bend as GroupSemantics
import ../structural_semantics/Core.bend as EffCore
import ../structural_semantics/Structural.bend as Structural
import ../structural_semantics/Interpret.bend as Interpret
import ../structural_semantics/Bridge.bend as Bridge
import ../compile_structure/Lookup.bend as Lookup
import ../compile_structure/Input.bend as CompileInput
import ../compile_structure/Family.bend as CompileFamily
import ../compile_local/Id.bend as LocalId
import ../compile_local/Bank.bend as LocalBank
import ../compile_basic/Compile.bend as Compile
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as FamOcc
import ../mcs_family/Roles.bend as Roles
import ../mcs_formulas/Code.bend as BankCode
import ../mcs_gluing/Code.bend as Gluing
import ../../FormalCD/vocabulary/Extension.bend as Extension
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../FormalCD/vocabulary/FormulaEquality.bend as FormulaEquality
import ../../FormalCD/vocabulary/Meaning.bend as VocabMeaning
import ../../FormalCD/disciplines/FormulaSatisfaction.bend as FormulaSatisfaction
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../../DPGraph/interpretation/Witness.bend as Witness
import ../../DPGraph/isomorphism/Iso.bend as Iso
import ../../DPGraph/multiplicity/Batch.bend as Batch
import ../../DPGraph/multiplicity/Embedding.bend as Embedding
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/multiplicity/Range.bend as Range
import ../../DPGraph/restriction/Model.bend as Model
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Semantics.bend as Semantics
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# SoSyM §5.5, §6.2.3–5, B.4–B.5, Appendices 5–6 (Clafer.Compile.Realization lines 192–309):
# realized-field group certificate and satisfaction correspondence, explicit-abstract
# cover/disjoint correspondence, 3-part realized bank model correspondence, local-bank
# extraction, authored constraint retention, structural correspondence, and whole-model
# equivalence over Structural.Configuration and InhCore.Satisfies.

# ============================================================================
# Section 1: Realized Field Certificate, Satisfaction & AST/Core Holds Bridges
# ============================================================================

# [impl->req~clafer-compile-realization~1]
type FieldCert<-ast: Traversal.AST, -rf: Occurrence.At(ast), -U: Data,
    -p: Bank.FieldId<ast,rf>,
    -binding: Graph.Code<Bank.field_vertices(ast,rf,p),Bank.field_edges(ast,rf,p),
      Vertex.Code<U>,Arrow.Code<U>>> is Type:
  FieldCert{
    +diagram: Graph.Code<Bank.field_vertices(ast,rf,p),Bank.field_edges(ast,rf,p),
      Vertex.Code<U>,Arrow.Code<U>>,
    primitive: Bank.field_raw_meaning(ast,rf,U,p,diagram),
    same: Graph.Same(Bank.field_vertices(ast,rf,p),Bank.field_edges(ast,rf,p),
      Vertex.Code<U>,Arrow.Code<U>,diagram,binding),
    head_ctx: GroupSemantics.HeadSame(Occurrence.At(ast),U,
      CompileFamily.family_code(ast,rf),Bank.field_val(ast,rf,p),binding,diagram),
    head_forth: GroupSemantics.HeadSame(Occurrence.At(ast),U,
      CompileFamily.family_code(ast,rf),Bank.field_val(ast,rf,p),diagram,binding),
    head_back: GroupSemantics.HeadSame(Occurrence.At(ast),U,
      CompileFamily.family_code(ast,rf),Bank.field_val(ast,rf,p),binding,diagram)
  }

def field_raw_transport(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +p: Bank.FieldId<ast,rf>,
    +d1: Graph.Code<Bank.field_vertices(ast,rf,p),Bank.field_edges(ast,rf,p),
      Vertex.Code<U>,Arrow.Code<U>>,
    +d2: Graph.Code<Bank.field_vertices(ast,rf,p),Bank.field_edges(ast,rf,p),
      Vertex.Code<U>,Arrow.Code<U>>,
    hs_ctx: GroupSemantics.HeadSame(Occurrence.At(ast),U,
      CompileFamily.family_code(ast,rf),Bank.field_val(ast,rf,p),d2,d1),
    hs12: GroupSemantics.HeadSame(Occurrence.At(ast),U,
      CompileFamily.family_code(ast,rf),Bank.field_val(ast,rf,p),d1,d2),
    hs21: GroupSemantics.HeadSame(Occurrence.At(ast),U,
      CompileFamily.family_code(ast,rf),Bank.field_val(ast,rf,p),d2,d1),
    raw: Bank.field_raw_meaning(ast,rf,U,p,d1)) ->
    Bank.field_raw_meaning(ast,rf,U,p,d2):
  +pv: Occurrence.At(ast) = Bank.field_val(ast,rf,p)
  +fam: Family.Code<Occurrence.At(ast)> = CompileFamily.family_code(ast,rf)
  x => cm2 =>
    GroupSemantics.raw_meaning_transport_box(Occurrence.At(ast),U,fam,pv,
      CompileFamily.row_at(ast,pv),{==},d1,d2,x,hs12,hs21,
      raw(x,GroupSemantics.context_mem_transport(Occurrence.At(ast),U,fam,pv,d2,d1,x,hs_ctx,cm2)))

def field_cert_of_raw(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +p: Bank.FieldId<ast,rf>,
    +d: Graph.Code<Bank.field_vertices(ast,rf,p),Bank.field_edges(ast,rf,p),
      Vertex.Code<U>,Arrow.Code<U>>,
    raw: Bank.field_raw_meaning(ast,rf,U,p,d)) ->
    FieldCert<ast,rf,U,p,d>:
  +pv: Occurrence.At(ast) = Bank.field_val(ast,rf,p)
  +fam: Family.Code<Occurrence.At(ast)> = CompileFamily.family_code(ast,rf)
  FieldCert{
    d,raw,
    Graph.refl(Bank.field_vertices(ast,rf,p),Bank.field_edges(ast,rf,p),
      Vertex.Code<U>,Arrow.Code<U>,d),
    GroupSemantics.head_same_refl(Occurrence.At(ast),U,fam,pv,d),
    GroupSemantics.head_same_refl(Occurrence.At(ast),U,fam,pv,d),
    GroupSemantics.head_same_refl(Occurrence.At(ast),U,fam,pv,d)
  }

def field_cert_to_meaning(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +p: Bank.FieldId<ast,rf>,
    +binding: Graph.Code<Bank.field_vertices(ast,rf,p),Bank.field_edges(ast,rf,p),
      Vertex.Code<U>,Arrow.Code<U>>,
    cert: FieldCert<ast,rf,U,p,binding>) ->
    Bank.field_meaning(ast,rf,U,p,binding):
  match cert:
    case FieldCert{diagram,prim,same,hctx,hforth,hback}:
      Witness.Evidence{diagram,prim,same}

def field_cert_to_raw(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +p: Bank.FieldId<ast,rf>,
    +binding: Graph.Code<Bank.field_vertices(ast,rf,p),Bank.field_edges(ast,rf,p),
      Vertex.Code<U>,Arrow.Code<U>>,
    cert: FieldCert<ast,rf,U,p,binding>) ->
    Bank.field_raw_meaning(ast,rf,U,p,binding):
  match cert:
    case FieldCert{diagram,prim,same,hctx,hforth,hback}:
      field_raw_transport(ast,rf,U,p,diagram,binding,hctx,hforth,hback,prim)

def field_cert_transport(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +p: Bank.FieldId<ast,rf>,
    +b1: Graph.Code<Bank.field_vertices(ast,rf,p),Bank.field_edges(ast,rf,p),
      Vertex.Code<U>,Arrow.Code<U>>,
    +b2: Graph.Code<Bank.field_vertices(ast,rf,p),Bank.field_edges(ast,rf,p),
      Vertex.Code<U>,Arrow.Code<U>>,
    same: Graph.Same(Bank.field_vertices(ast,rf,p),Bank.field_edges(ast,rf,p),
      Vertex.Code<U>,Arrow.Code<U>,b1,b2),
    hs_ctx: GroupSemantics.HeadSame(Occurrence.At(ast),U,
      CompileFamily.family_code(ast,rf),Bank.field_val(ast,rf,p),b2,b1),
    hs_forth: GroupSemantics.HeadSame(Occurrence.At(ast),U,
      CompileFamily.family_code(ast,rf),Bank.field_val(ast,rf,p),b1,b2),
    hs_back: GroupSemantics.HeadSame(Occurrence.At(ast),U,
      CompileFamily.family_code(ast,rf),Bank.field_val(ast,rf,p),b2,b1),
    cert: FieldCert<ast,rf,U,p,b1>) ->
    FieldCert<ast,rf,U,p,b2>:
  match cert:
    case FieldCert{diagram,prim,same0,hctx0,hforth0,hback0}:
      +pv: Occurrence.At(ast) = Bank.field_val(ast,rf,p)
      +fam: Family.Code<Occurrence.At(ast)> = CompileFamily.family_code(ast,rf)
      FieldCert{
        diagram,prim,
        Graph.trans(Bank.field_vertices(ast,rf,p),Bank.field_edges(ast,rf,p),
          Vertex.Code<U>,Arrow.Code<U>,diagram,b1,b2,same0,same),
        GroupSemantics.head_same_trans(Occurrence.At(ast),U,fam,pv,b2,b1,diagram,hs_ctx,hctx0),
        GroupSemantics.head_same_trans(Occurrence.At(ast),U,fam,pv,diagram,b1,b2,hforth0,hs_forth),
        GroupSemantics.head_same_trans(Occurrence.At(ast),U,fam,pv,b2,b1,diagram,hs_back,hback0)
      }

def field_raw_to(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    +p: Bank.FieldId<ast,rf>,
    bct: GroupSemantics.BatchChildTyped(EffCore.entry_count(ast),U,
      CompileFamily.family_code(ast,rf),s,Bank.field_val(ast,rf,p)),
    raw: Bank.field_raw_meaning(ast,rf,U,p,
      GroupSemantics.ast_group_diagram(ast,rf,U,s,Bank.field_val(ast,rf,p)))) ->
    GroupSupport.Holds(EffCore.entry_count(ast),U,
      CompileFamily.family_code(ast,rf),s,Bank.field_val(ast,rf,p)):
  +pv: Occurrence.At(ast) = Bank.field_val(ast,rf,p)
  x => hx =>
    GroupSemantics.ast_raw_to_box(ast,rf,U,s,pv,x,bct(x),
      raw(x,GroupSupport.ContextWitness{Structural.head_at(EffCore.entry_count(ast),U,s,pv),{==},hx}))

def field_raw_of(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    +p: Bank.FieldId<ast,rf>,
    bct: GroupSemantics.BatchChildTyped(EffCore.entry_count(ast),U,
      CompileFamily.family_code(ast,rf),s,Bank.field_val(ast,rf,p)),
    holds: GroupSupport.Holds(EffCore.entry_count(ast),U,
      CompileFamily.family_code(ast,rf),s,Bank.field_val(ast,rf,p))) ->
    Bank.field_raw_meaning(ast,rf,U,p,
      GroupSemantics.ast_group_diagram(ast,rf,U,s,Bank.field_val(ast,rf,p))):
  +pv: Occurrence.At(ast) = Bank.field_val(ast,rf,p)
  x => cm =>
    GroupSemantics.ast_raw_of_box(ast,rf,U,s,pv,x,bct(x),
      holds(x,GroupSemantics.ast_context_mem_to_in_head(ast,rf,U,s,pv,x,cm)))

# [proof->req~clafer-compile-realization~1]
def field_cert_to(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    +p: Bank.FieldId<ast,rf>,
    bct: GroupSemantics.BatchChildTyped(EffCore.entry_count(ast),U,
      CompileFamily.family_code(ast,rf),s,Bank.field_val(ast,rf,p)),
    cert: FieldCert<ast,rf,U,p,
      GroupSemantics.ast_group_diagram(ast,rf,U,s,Bank.field_val(ast,rf,p))>) ->
    GroupSupport.Holds(EffCore.entry_count(ast),U,
      CompileFamily.family_code(ast,rf),s,Bank.field_val(ast,rf,p)):
  field_raw_to(ast,rf,U,s,p,bct,
    field_cert_to_raw(ast,rf,U,p,
      GroupSemantics.ast_group_diagram(ast,rf,U,s,Bank.field_val(ast,rf,p)),cert))

def field_cert_of(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    +p: Bank.FieldId<ast,rf>,
    bct: GroupSemantics.BatchChildTyped(EffCore.entry_count(ast),U,
      CompileFamily.family_code(ast,rf),s,Bank.field_val(ast,rf,p)),
    holds: GroupSupport.Holds(EffCore.entry_count(ast),U,
      CompileFamily.family_code(ast,rf),s,Bank.field_val(ast,rf,p))) ->
    FieldCert<ast,rf,U,p,
      GroupSemantics.ast_group_diagram(ast,rf,U,s,Bank.field_val(ast,rf,p))>:
  field_cert_of_raw(ast,rf,U,p,
    GroupSemantics.ast_group_diagram(ast,rf,U,s,Bank.field_val(ast,rf,p)),
    field_raw_of(ast,rf,U,s,p,bct,holds))

# [proof->req~clafer-compile-realization~1]
def field_of(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
        Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    +p: Bank.FieldId<ast,rf>,
    bct: GroupSemantics.BatchChildTyped(EffCore.entry_count(ast),U,
      CompileFamily.family_code(ast,rf),s,Bank.field_val(ast,rf,p)),
    holds: GroupSupport.Holds(EffCore.entry_count(ast),U,
      CompileFamily.family_code(ast,rf),s,Bank.field_val(ast,rf,p))) ->
    FormulaSatisfaction.At(
      Bank.RealizedSymbols(ast,rf),
      Bank.RealizedVocabVertices(ast,rf,attachments),
      Bank.RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Vertex.Code<U>,Arrow.Code<U>,
      Bank.realized_meaning(ast,rf,attachments,U,authored),
      Bridge.interpret_ast_code(ast,rf,U,s),
      Bank.field_formula(ast,rf,attachments,p)):
  Bank.introduce_field_meaning(ast,rf,U,p,
    GroupSemantics.ast_group_diagram(ast,rf,U,s,Bank.field_val(ast,rf,p)),
    field_raw_of(ast,rf,U,s,p,bct,holds))

# Direct child-witness extraction from Bank.field_meaning when lower bound >= 1 (no FieldCert needed).
def cast_in_range_range(-H: Data, -I: Data, +key: Fn.Code<H,I>,
    -r1: Builtin.Range, -r2: Builtin.Range,
    eq: {r1 == r2 : Builtin.Range},
    b: Range.InRange(H,I,key,r1)) -> Range.InRange(H,I,key,r2):
  %eq : Range.InRange(H,I,key,_)
  b

def in_range_nonempty_elem_res(-H: Data, -I: Data, +key: Fn.Code<H,I>,
    +k: Nat, +rel: Iso.Code<Index.At(1n+k),H>,
    res: Batch.ForwardAt(Unit,Unit,Index.At(1n+k),H,
      Embedding.point(Index.At(1n+k)),Embedding.point(H),
      rel,1n,Finite.Cell{Index.zero(k),Unit{}})) -> H:
  match res:
    case (Finite.Cell{w,wt},rels): w

def in_range_nonempty_elem(-H: Data, -I: Data, +key: Fn.Code<H,I>,
    +k: Nat, +u: Builtin.Upper,
    b: Range.InRange(H,I,key,Builtin.Range{1n+k,u})) -> H:
  match b:
    case (Embedding.Embedding{rel,forth,out,into},hi):
      in_range_nonempty_elem_res(H,I,key,k,rel,forth(1n,Finite.Cell{Index.zero(k),Unit{}}))

def field_meaning_nonempty_child_w(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +p: Bank.FieldId<ast,rf>,
    +d1: Graph.Code<Bank.field_vertices(ast,rf,p),Bank.field_edges(ast,rf,p),Vertex.Code<U>,Arrow.Code<U>>,
    +d2: Graph.Code<Bank.field_vertices(ast,rf,p),Bank.field_edges(ast,rf,p),Vertex.Code<U>,Arrow.Code<U>>,
    ee: Fn.Same(Bank.field_edges(ast,rf,p),Arrow.Code<U>,
      Graph.edge_code(Bank.field_vertices(ast,rf,p),Bank.field_edges(ast,rf,p),Vertex.Code<U>,Arrow.Code<U>,d1),
      Graph.edge_code(Bank.field_vertices(ast,rf,p),Bank.field_edges(ast,rf,p),Vertex.Code<U>,Arrow.Code<U>,d2)),
    +x: U,
    w: GroupSupport.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,rf),Bank.field_val(ast,rf,p),d1,x>) ->
    GroupSupport.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,rf),Bank.field_val(ast,rf,p),d2,x>:
  match d1:
    case Graph.Code{dv1,Fn.Code{de1}}:
      match d2:
        case Graph.Code{dv2,Fn.Code{de2}}:
          match w:
            case GroupSupport.ObjectsWitness{c,y,arr,arr_at,mem}:
              +c: GroupSupport.Child<Occurrence.At(ast),CompileFamily.family_code(ast,rf),Bank.field_val(ast,rf,p)> = c
              GroupSemantics.objects_fiber_cast_one(Occurrence.At(ast),U,
                CompileFamily.family_code(ast,rf),Bank.field_val(ast,rf,p),
                Graph.Code{dv1,Fn.Code{de1}},Graph.Code{dv2,Fn.Code{de2}},
                x,c,y,arr,arr_at,mem,ee(GroupSupport.HeadEdge{c}))

def field_meaning_nonempty_child_box(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +p: Bank.FieldId<ast,rf>,
    +d1: Graph.Code<Bank.field_vertices(ast,rf,p),Bank.field_edges(ast,rf,p),Vertex.Code<U>,Arrow.Code<U>>,
    +d2: Graph.Code<Bank.field_vertices(ast,rf,p),Bank.field_edges(ast,rf,p),Vertex.Code<U>,Arrow.Code<U>>,
    ee: Fn.Same(Bank.field_edges(ast,rf,p),Arrow.Code<U>,
      Graph.edge_code(Bank.field_vertices(ast,rf,p),Bank.field_edges(ast,rf,p),Vertex.Code<U>,Arrow.Code<U>,d1),
      Graph.edge_code(Bank.field_vertices(ast,rf,p),Bank.field_edges(ast,rf,p),Vertex.Code<U>,Arrow.Code<U>,d2)),
    +x: U, +k: Nat, +u: Builtin.Upper,
    +hr: {Defaults.group_range(Syntax.effective_group(Family.group(Occurrence.At(ast),
            CompileFamily.row_at(ast,Bank.field_val(ast,rf,p))))) == Builtin.Range{1n+k,u} : Builtin.Range},
    gbox: GroupSupport.GroupInRange(Occurrence.At(ast),
      GroupSupport.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,rf),Bank.field_val(ast,rf,p),d1,x>,
      U,CompileFamily.family_code(ast,rf),Bank.field_val(ast,rf,p),
      GroupSupport.objects_fiber_key(Occurrence.At(ast),U,CompileFamily.family_code(ast,rf),Bank.field_val(ast,rf,p),d1,x))) ->
    GroupSupport.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,rf),Bank.field_val(ast,rf,p),d2,x>:
  match gbox:
    case GroupSupport.GroupRangeBox{bounds}:
      +pv: Occurrence.At(ast) = Bank.field_val(ast,rf,p)
      +fam: Family.Code<Occurrence.At(ast)> = CompileFamily.family_code(ast,rf)
      field_meaning_nonempty_child_w(ast,rf,U,p,d1,d2,ee,x,
        in_range_nonempty_elem(
          GroupSupport.ObjectsFiber<Occurrence.At(ast),U,fam,pv,d1,x>,U,
          GroupSupport.objects_fiber_key(Occurrence.At(ast),U,fam,pv,d1,x),
          k,u,
          cast_in_range_range(
            GroupSupport.ObjectsFiber<Occurrence.At(ast),U,fam,pv,d1,x>,U,
            GroupSupport.objects_fiber_key(Occurrence.At(ast),U,fam,pv,d1,x),
            Defaults.group_range(Syntax.effective_group(Family.group(Occurrence.At(ast),CompileFamily.row_at(ast,pv)))),
            Builtin.Range{1n+k,u},hr,bounds)))

def field_meaning_nonempty_child_step(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +p: Bank.FieldId<ast,rf>,
    +d1: Graph.Code<Bank.field_vertices(ast,rf,p),Bank.field_edges(ast,rf,p),Vertex.Code<U>,Arrow.Code<U>>,
    +d2: Graph.Code<Bank.field_vertices(ast,rf,p),Bank.field_edges(ast,rf,p),Vertex.Code<U>,Arrow.Code<U>>,
    raw: Bank.field_raw_meaning(ast,rf,U,p,d1),
    same: Graph.Same(Bank.field_vertices(ast,rf,p),Bank.field_edges(ast,rf,p),Vertex.Code<U>,Arrow.Code<U>,d1,d2),
    +x: U,
    cm2: GroupSupport.ContextMember<Occurrence.At(ast),U,CompileFamily.family_code(ast,rf),Bank.field_val(ast,rf,p),d2,x>,
    +k: Nat, +u: Builtin.Upper,
    +hr: {Defaults.group_range(Syntax.effective_group(Family.group(Occurrence.At(ast),
            CompileFamily.row_at(ast,Bank.field_val(ast,rf,p))))) == Builtin.Range{1n+k,u} : Builtin.Range}) ->
    GroupSupport.ObjectsFiber<Occurrence.At(ast),U,CompileFamily.family_code(ast,rf),Bank.field_val(ast,rf,p),d2,x>:
  match d1:
    case Graph.Code{Fn.Code{dv1},Fn.Code{de1}}:
      match d2:
        case Graph.Code{Fn.Code{dv2},Fn.Code{de2}}:
          match same:
            case (ev,ee):
              match cm2:
                case GroupSupport.ContextWitness{v2,v2_at,mem2}:
                  +pv: Occurrence.At(ast) = Bank.field_val(ast,rf,p)
                  +fam: Family.Code<Occurrence.At(ast)> = CompileFamily.family_code(ast,rf)
                  +ctx: GroupSupport.Vertex(Occurrence.At(ast),fam,pv) = GroupSupport.context(Occurrence.At(ast),fam,pv)
                  +eqv: {v2 == dv1(ctx) : Vertex.Code<U>} =
                    Equal.trans(Vertex.Code<U>,v2,dv2(ctx),dv1(ctx),v2_at,
                      Equal.sym(Vertex.Code<U>,dv1(ctx),dv2(ctx),ev(ctx)))
                  +cm1: GroupSupport.ContextMember<Occurrence.At(ast),U,fam,pv,Graph.Code{Fn.Code{dv1},Fn.Code{de1}},x> =
                    GroupSupport.ContextWitness{v2,eqv,mem2}
                  field_meaning_nonempty_child_box(ast,rf,U,p,
                    Graph.Code{Fn.Code{dv1},Fn.Code{de1}},
                    Graph.Code{Fn.Code{dv2},Fn.Code{de2}},
                    ee,x,k,u,hr,raw(x,cm1))

def field_meaning_nonempty_child(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    +p: Bank.FieldId<ast,rf>,
    +x: U,
    hx: Structural.InHead(EffCore.entry_count(ast),U,s,Bank.field_val(ast,rf,p),x),
    +k: Nat, +u: Builtin.Upper,
    +hr: {Defaults.group_range(Syntax.effective_group(Family.group(Occurrence.At(ast),
            CompileFamily.row_at(ast,Bank.field_val(ast,rf,p))))) == Builtin.Range{1n+k,u} : Builtin.Range},
    m: Bank.field_meaning(ast,rf,U,p,GroupSemantics.ast_group_diagram(ast,rf,U,s,Bank.field_val(ast,rf,p)))) ->
    GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,Bank.field_val(ast,rf,p),x>:
  match m:
    case Witness.Evidence{diagram,raw,same}:
      +pv: Occurrence.At(ast) = Bank.field_val(ast,rf,p)
      GroupSemantics.ast_obj_to_child_fiber(ast,rf,U,s,pv,x,
        field_meaning_nonempty_child_step(ast,rf,U,p,diagram,
          GroupSemantics.ast_group_diagram(ast,rf,U,s,pv),
          raw,same,x,
          GroupSupport.ContextWitness{Structural.head_at(EffCore.entry_count(ast),U,s,pv),{==},hx},
          k,u,hr))

# Bidirectional Holds bridge between CompileFamily.family_code(ast,rf) and EffCore.core_family.
def core_parent_to_ast(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +c: Occurrence.At(ast), +a: Occurrence.At(ast),
    pe: Family.ParentAt(Occurrence.At(ast),
      EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),c,Some{a})) ->
    Family.ParentAt(Occurrence.At(ast),CompileFamily.family_code(ast,rf),c,Some{a}):
  Equal.trans(Maybe<&2,Occurrence.At(ast)>,
    Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c)),
    EffCore.row_parent(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),c),
    Some{a},
    Equal.cong(Family.Row<Occurrence.At(ast)>,Maybe<&2,Occurrence.At(ast)>,
      Family.parent(Occurrence.At(ast)),
      CompileFamily.row_at(ast,c),
      EffCore.row_at(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),c),
      Equal.sym(Family.Row<Occurrence.At(ast)>,
        EffCore.row_at(EffCore.entry_count(ast),EffCore.erase_code(ast,rf),c),
        CompileFamily.row_at(ast,c),
        EffCore.erase_row_eq(ast,rf,c))),
    pe)

def ast_child_fiber_to_core(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>, +d: Occurrence.At(ast), +x: U,
    w: GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x>) ->
    GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,
      EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x>:
  match w:
    case GroupSupport.ChildObjectWitness{a,ha,c,pe,obj,mem}:
      GroupSupport.ChildObjectWitness{
        a,GroupSemantics.ast_anc_to_core(ast,rf,d,a,ha),
        c,GroupSemantics.ast_parent_to_core(ast,rf,c,a,pe),
        obj,mem}

def ast_child_fiber_to_core_key(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>, +d: Occurrence.At(ast), +x: U,
    +w: GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x>) ->
    {GroupSupport.child_objects_obj(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x,w) ==
     GroupSupport.child_objects_obj(EffCore.entry_count(ast),U,
       EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x,
       ast_child_fiber_to_core(ast,rf,U,s,d,x,w)) : U}:
  match w:
    case GroupSupport.ChildObjectWitness{a,ha,c,pe,obj,mem}: {==}

def core_child_fiber_to_ast(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>, +d: Occurrence.At(ast), +x: U,
    w: GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,
      EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x>) ->
    GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x>:
  match w:
    case GroupSupport.ChildObjectWitness{a,ha,c,pe,obj,mem}:
      GroupSupport.ChildObjectWitness{
        a,GroupSemantics.core_anc_to_ast(ast,rf,d,a,ha),
        c,core_parent_to_ast(ast,rf,c,a,pe),
        obj,mem}

def core_child_fiber_to_ast_key(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>, +d: Occurrence.At(ast), +x: U,
    +w: GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,
      EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x>) ->
    {GroupSupport.child_objects_obj(EffCore.entry_count(ast),U,
       EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x,w) ==
     GroupSupport.child_objects_obj(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x,
       core_child_fiber_to_ast(ast,rf,U,s,d,x,w)) : U}:
  match w:
    case GroupSupport.ChildObjectWitness{a,ha,c,pe,obj,mem}: {==}

def ast_to_core_child_code(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>, +d: Occurrence.At(ast), +x: U) ->
    Iso.Code<
      GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x>,
      GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,
        EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x>>:
  Iso.Code{w1 => w2 =>
    {GroupSupport.child_objects_obj(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x,w1) ==
     GroupSupport.child_objects_obj(EffCore.entry_count(ast),U,
       EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x,w2) : U}}

def ast_to_core_child_batch_step(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>, +d: Occurrence.At(ast), +x: U, +q: Nat,
    +w: GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x>,
    +wt: Finite.Vec(GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x>,q),
    rec: Batch.ForwardAt(Unit,Unit,
      GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x>,
      GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,
        EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x>,
      Embedding.point(GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x>),
      Embedding.point(GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,
        EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x>),
      ast_to_core_child_code(ast,rf,U,s,d,x),q,wt)) ->
    Batch.ForwardAt(Unit,Unit,
      GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x>,
      GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,
        EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x>,
      Embedding.point(GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x>),
      Embedding.point(GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,
        EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x>),
      ast_to_core_child_code(ast,rf,U,s,d,x),1n+q,Finite.Cell{w,wt}):
  match rec:
    case (+ys,rels):
      +w2: GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,
        EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x> =
        ast_child_fiber_to_core(ast,rf,U,s,d,x,w)
      (Finite.Cell{w2,ys},
       Finite.Cell{Iso.Rel{Iso.Witness{ast_child_fiber_to_core_key(ast,rf,U,s,d,x,w)},Ends.Ends{{==},{==}}},rels})

def ast_to_core_child_batch(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>, +d: Occurrence.At(ast), +x: U, +len: Nat,
    +ws: Finite.Vec(GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x>,len)) ->
    Batch.ForwardAt(Unit,Unit,
      GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x>,
      GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,
        EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x>,
      Embedding.point(GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x>),
      Embedding.point(GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,
        EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x>),
      ast_to_core_child_code(ast,rf,U,s,d,x),len,ws):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+q:
      match ws:
        case Finite.Cell{w,wt}:
          ast_to_core_child_batch_step(ast,rf,U,s,d,x,q,w,wt,
            ast_to_core_child_batch(ast,rf,U,s,d,x,q,wt))

def ast_to_core_child_embedding(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>, +d: Occurrence.At(ast), +x: U) ->
    Embedding.Embedding<
      GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x>,
      GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,
        EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x>,
      U,U,
      GroupSupport.child_objects_key(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x),
      GroupSupport.child_objects_key(EffCore.entry_count(ast),U,
        EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x)>:
  Embedding.Embedding{
    ast_to_core_child_code(ast,rf,U,s,d,x),
    len => ws => ast_to_core_child_batch(ast,rf,U,s,d,x,len,ws),
    x1 => x2 => y1 => y2 => same => r1 => r2 =>
      GroupSemantics.same_key_rel_out(
        GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x>,
        GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,
          EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x>,
        U,
        GroupSupport.child_objects_key(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x),
        GroupSupport.child_objects_key(EffCore.entry_count(ast),U,
          EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x),
        x1,x2,y1,y2,same,r1,r2),
    x1 => x2 => y1 => y2 => same => r1 => r2 =>
      GroupSemantics.same_key_rel_into(
        GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x>,
        GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,
          EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x>,
        U,
        GroupSupport.child_objects_key(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x),
        GroupSupport.child_objects_key(EffCore.entry_count(ast),U,
          EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x),
        x1,x2,y1,y2,same,r1,r2)
  }

def core_to_ast_child_code(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>, +d: Occurrence.At(ast), +x: U) ->
    Iso.Code<
      GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,
        EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x>,
      GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x>>:
  Iso.Code{w1 => w2 =>
    {GroupSupport.child_objects_obj(EffCore.entry_count(ast),U,
       EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x,w1) ==
     GroupSupport.child_objects_obj(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x,w2) : U}}

def core_to_ast_child_batch_step(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>, +d: Occurrence.At(ast), +x: U, +q: Nat,
    +w: GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,
      EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x>,
    +wt: Finite.Vec(GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,
      EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x>,q),
    rec: Batch.ForwardAt(Unit,Unit,
      GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,
        EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x>,
      GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x>,
      Embedding.point(GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,
        EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x>),
      Embedding.point(GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x>),
      core_to_ast_child_code(ast,rf,U,s,d,x),q,wt)) ->
    Batch.ForwardAt(Unit,Unit,
      GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,
        EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x>,
      GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x>,
      Embedding.point(GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,
        EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x>),
      Embedding.point(GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x>),
      core_to_ast_child_code(ast,rf,U,s,d,x),1n+q,Finite.Cell{w,wt}):
  match rec:
    case (+ys,rels):
      +w2: GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x> =
        core_child_fiber_to_ast(ast,rf,U,s,d,x,w)
      (Finite.Cell{w2,ys},
       Finite.Cell{Iso.Rel{Iso.Witness{core_child_fiber_to_ast_key(ast,rf,U,s,d,x,w)},Ends.Ends{{==},{==}}},rels})

def core_to_ast_child_batch(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>, +d: Occurrence.At(ast), +x: U, +len: Nat,
    +ws: Finite.Vec(GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,
      EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x>,len)) ->
    Batch.ForwardAt(Unit,Unit,
      GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,
        EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x>,
      GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x>,
      Embedding.point(GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,
        EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x>),
      Embedding.point(GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x>),
      core_to_ast_child_code(ast,rf,U,s,d,x),len,ws):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+q:
      match ws:
        case Finite.Cell{w,wt}:
          core_to_ast_child_batch_step(ast,rf,U,s,d,x,q,w,wt,
            core_to_ast_child_batch(ast,rf,U,s,d,x,q,wt))

def core_to_ast_child_embedding(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>, +d: Occurrence.At(ast), +x: U) ->
    Embedding.Embedding<
      GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,
        EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x>,
      GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x>,
      U,U,
      GroupSupport.child_objects_key(EffCore.entry_count(ast),U,
        EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x),
      GroupSupport.child_objects_key(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x)>:
  Embedding.Embedding{
    core_to_ast_child_code(ast,rf,U,s,d,x),
    len => ws => core_to_ast_child_batch(ast,rf,U,s,d,x,len,ws),
    x1 => x2 => y1 => y2 => same => r1 => r2 =>
      GroupSemantics.same_key_rel_out(
        GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,
          EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x>,
        GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x>,
        U,
        GroupSupport.child_objects_key(EffCore.entry_count(ast),U,
          EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x),
        GroupSupport.child_objects_key(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x),
        x1,x2,y1,y2,same,r1,r2),
    x1 => x2 => y1 => y2 => same => r1 => r2 =>
      GroupSemantics.same_key_rel_into(
        GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,
          EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x>,
        GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x>,
        U,
        GroupSupport.child_objects_key(EffCore.entry_count(ast),U,
          EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x),
        GroupSupport.child_objects_key(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x),
        x1,x2,y1,y2,same,r1,r2)
  }

def ast_holds_to_core_box(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>, +d: Occurrence.At(ast), +x: U,
    gbox: GroupSupport.GroupInRange(Occurrence.At(ast),
      GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x>,
      U,CompileFamily.family_code(ast,rf),d,
      GroupSupport.child_objects_key(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x))) ->
    GroupSupport.GroupInRange(Occurrence.At(ast),
      GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,
        EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x>,
      U,EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),d,
      GroupSupport.child_objects_key(EffCore.entry_count(ast),U,
        EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x)):
  match gbox:
    case GroupSupport.GroupRangeBox{bounds}:
      +n: Nat = EffCore.entry_count(ast)
      +e: EffCore.Core<n> = EffCore.erase_code(ast,rf)
      GroupSupport.GroupRangeBox{
        GroupSemantics.cast_in_range_row(Occurrence.At(ast),
          GroupSupport.ChildObjectsFiber<n,U,EffCore.core_family(n,e),s,d,x>,U,
          CompileFamily.row_at(ast,d),EffCore.row_at(n,e,d),
          GroupSupport.child_objects_key(n,U,EffCore.core_family(n,e),s,d,x),
          Equal.sym(Family.Row<Occurrence.At(ast)>,EffCore.row_at(n,e,d),CompileFamily.row_at(ast,d),
            EffCore.erase_row_eq(ast,rf,d)),
          Range.transport(
            GroupSupport.ChildObjectsFiber<n,U,CompileFamily.family_code(ast,rf),s,d,x>,
            GroupSupport.ChildObjectsFiber<n,U,EffCore.core_family(n,e),s,d,x>,U,U,
            GroupSupport.child_objects_key(n,U,CompileFamily.family_code(ast,rf),s,d,x),
            GroupSupport.child_objects_key(n,U,EffCore.core_family(n,e),s,d,x),
            Defaults.group_range(Syntax.effective_group(Family.group(Occurrence.At(ast),CompileFamily.row_at(ast,d)))),
            ast_to_core_child_embedding(ast,rf,U,s,d,x),
            core_to_ast_child_embedding(ast,rf,U,s,d,x),
            bounds))}

def ast_holds_to_core_holds(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>, +d: Occurrence.At(ast),
    holds: GroupSupport.Holds(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d)) ->
    GroupSupport.Holds(EffCore.entry_count(ast),U,
      EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d):
  x => hx => ast_holds_to_core_box(ast,rf,U,s,d,x,holds(x,hx))

def core_holds_to_ast_box(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>, +d: Occurrence.At(ast), +x: U,
    gbox: GroupSupport.GroupInRange(Occurrence.At(ast),
      GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,
        EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x>,
      U,EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),d,
      GroupSupport.child_objects_key(EffCore.entry_count(ast),U,
        EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d,x))) ->
    GroupSupport.GroupInRange(Occurrence.At(ast),
      GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x>,
      U,CompileFamily.family_code(ast,rf),d,
      GroupSupport.child_objects_key(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d,x)):
  match gbox:
    case GroupSupport.GroupRangeBox{bounds}:
      +n: Nat = EffCore.entry_count(ast)
      +e: EffCore.Core<n> = EffCore.erase_code(ast,rf)
      GroupSupport.GroupRangeBox{
        Range.transport(
          GroupSupport.ChildObjectsFiber<n,U,EffCore.core_family(n,e),s,d,x>,
          GroupSupport.ChildObjectsFiber<n,U,CompileFamily.family_code(ast,rf),s,d,x>,U,U,
          GroupSupport.child_objects_key(n,U,EffCore.core_family(n,e),s,d,x),
          GroupSupport.child_objects_key(n,U,CompileFamily.family_code(ast,rf),s,d,x),
          Defaults.group_range(Syntax.effective_group(Family.group(Occurrence.At(ast),CompileFamily.row_at(ast,d)))),
          core_to_ast_child_embedding(ast,rf,U,s,d,x),
          ast_to_core_child_embedding(ast,rf,U,s,d,x),
          GroupSemantics.cast_in_range_row(Occurrence.At(ast),
            GroupSupport.ChildObjectsFiber<n,U,EffCore.core_family(n,e),s,d,x>,U,
            EffCore.row_at(n,e,d),CompileFamily.row_at(ast,d),
            GroupSupport.child_objects_key(n,U,EffCore.core_family(n,e),s,d,x),
            EffCore.erase_row_eq(ast,rf,d),
            bounds))}

def core_holds_to_ast_holds(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>, +d: Occurrence.At(ast),
    holds: GroupSupport.Holds(EffCore.entry_count(ast),U,
      EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d)) ->
    GroupSupport.Holds(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d):
  x => hx => core_holds_to_ast_box(ast,rf,U,s,d,x,holds(x,hx))

# ============================================================================
# Section 2: Explicit-Abstract Correspondence (abstract_to, abstract_of)
# ============================================================================

# [proof->req~clafer-compile-realization~1]
def abstract_to(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
        Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    inh: Structural.Inherits(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s),
    sat_cov: @+p: Bank.ExplicitId<ast,rf> ->
      FormulaSatisfaction.At(
        Bank.RealizedSymbols(ast,rf),
        Bank.RealizedVocabVertices(ast,rf,attachments),
        Bank.RealizedVocabEdges(ast,rf,attachments),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        Vertex.Code<U>,Arrow.Code<U>,
        Bank.realized_meaning(ast,rf,attachments,U,authored),
        Bridge.interpret_ast_code(ast,rf,U,s),
        Bank.abstract_formula(ast,rf,attachments,p,False{})),
    certs_disj: @+p: Bank.ExplicitId<ast,rf> ->
      Fan.DisjointCert<U,Fan.ast_member_count(ast,rf,Bank.explicit_val(ast,rf,p)),
        Graph.compose(
          Arity.Fan<Index.At(Fan.ast_member_count(ast,rf,Bank.explicit_val(ast,rf,p)))>,
          Index.At(Fan.ast_member_count(ast,rf,Bank.explicit_val(ast,rf,p))),
          Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          Vertex.Code<U>,Arrow.Code<U>,
          Fan.ast_fan_binding(ast,rf,Bank.explicit_val(ast,rf,p)),
          Bridge.interpret_ast_code(ast,rf,U,s))>) ->
    InhCore.Abstracts(EffCore.entry_count(ast),U,InhCore.of_ast(ast,rf),s):
  d => hd =>
    +p: Bank.ExplicitId<ast,rf> = Bank.ExplicitId{d,hd}
    (Fan.ast_cover_to(ast,rf,U,s,d,
       Bank.abstract_cover_sat_to(ast,rf,attachments,U,authored,
         Bridge.interpret_ast_code(ast,rf,U,s),p,sat_cov(p))),
     Fan.ast_disjoint_to(ast,rf,U,s,d,inh,certs_disj(p)))

def abstract_of_at(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
        Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    adms: Structural.Copies(4n,Structural.Admitted(EffCore.entry_count(ast),U,s)),
    +p: Bank.ExplicitId<ast,rf>, +disjoint: Bool,
    pair: Structural.AbstractCoverAt(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s,Bank.explicit_val(ast,rf,p)) &
          Structural.AbstractDisjointAt(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s,Bank.explicit_val(ast,rf,p))) ->
    FormulaSatisfaction.At(
      Bank.RealizedSymbols(ast,rf),
      Bank.RealizedVocabVertices(ast,rf,attachments),
      Bank.RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Vertex.Code<U>,Arrow.Code<U>,
      Bank.realized_meaning(ast,rf,attachments,U,authored),
      Bridge.interpret_ast_code(ast,rf,U,s),
      Bank.abstract_formula(ast,rf,attachments,p,disjoint)):
  match disjoint:
    case False{}:
      match pair:
        case (cov,disj):
          Bank.abstract_cover_sat_of(ast,rf,attachments,U,authored,
            Bridge.interpret_ast_code(ast,rf,U,s),p,
            Fan.ast_cover_of(ast,rf,U,s,Bank.explicit_val(ast,rf,p),adms,cov))
    case True{}:
      match pair:
        case (cov,disj):
          Bank.abstract_disjoint_sat_of(ast,rf,attachments,U,authored,
            Bridge.interpret_ast_code(ast,rf,U,s),p,
            Fan.ast_disjoint_of(ast,rf,U,s,Bank.explicit_val(ast,rf,p),adms,disj))

# [proof->req~clafer-compile-realization~1]
def abstract_of(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
        Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    adms: Structural.Copies(4n,Structural.Admitted(EffCore.entry_count(ast),U,s)),
    abs: InhCore.Abstracts(EffCore.entry_count(ast),U,InhCore.of_ast(ast,rf),s)) ->
    (@+p: Bank.ExplicitId<ast,rf> -> @+disjoint: Bool ->
      FormulaSatisfaction.At(
        Bank.RealizedSymbols(ast,rf),
        Bank.RealizedVocabVertices(ast,rf,attachments),
        Bank.RealizedVocabEdges(ast,rf,attachments),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        Vertex.Code<U>,Arrow.Code<U>,
        Bank.realized_meaning(ast,rf,attachments,U,authored),
        Bridge.interpret_ast_code(ast,rf,U,s),
        Bank.abstract_formula(ast,rf,attachments,p,disjoint))):
  p => disjoint =>
    abstract_of_at(ast,rf,attachments,U,authored,s,adms,p,disjoint,
      abs(Bank.explicit_val(ast,rf,p),Bank.explicit_prop(ast,rf,p)))

# ============================================================================
# Section 3: Model Type Aliases & Bank Model Correspondence
# ============================================================================

def RealizedBankIsModel(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
        Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +m: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  Model.IsModel(
    Bank.RealizedSymbols(ast,rf),
    Bank.RealizedVocabVertices(ast,rf,attachments),
    Bank.RealizedVocabEdges(ast,rf,attachments),
    Bank.realized_vocab_arity(ast,rf,attachments),
    Occurrence.At(ast),Groups.GroupMapId(ast,rf),
    Vertex.Code<U>,Arrow.Code<U>,
    Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
      CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
    BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Bank.RealizedFormulaId<ast,rf>,Bank.RealizedSymbols(ast,rf),
      Bank.RealizedVocabVertices(ast,rf,attachments),
      Bank.RealizedVocabEdges(ast,rf,attachments),
      Bank.realized_bank(ast,rf,hnodup,attachments)),
    Bank.realized_meaning(ast,rf,attachments,U,authored),m)

def CompleteBankIsModel(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
        Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +m: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  Model.IsModel(
    Groups.GroupSymbols(ast,rf),
    Groups.GroupVocabVertices(ast,rf,attachments),
    Groups.GroupVocabEdges(ast,rf,attachments),
    Groups.group_vocab_arity(ast,rf,attachments),
    Occurrence.At(ast),Groups.GroupMapId(ast,rf),
    Vertex.Code<U>,Arrow.Code<U>,
    Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
      CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
    BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Groups.CompleteFormulaId(ast,rf),Groups.GroupSymbols(ast,rf),
      Groups.GroupVocabVertices(ast,rf,attachments),
      Groups.GroupVocabEdges(ast,rf,attachments),
      Groups.complete_bank(ast,rf,hnodup,attachments)),
    Groups.group_meaning(ast,rf,attachments,U,authored),m)

def GluedRealizedIsModel(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
        Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +m: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  Model.IsModel(
    Bank.RealizedSymbols(ast,rf),
    Bank.RealizedVocabVertices(ast,rf,attachments),
    Bank.RealizedVocabEdges(ast,rf,attachments),
    Bank.realized_vocab_arity(ast,rf,attachments),
    Occurrence.At(ast),Groups.GroupMapId(ast,rf),
    Vertex.Code<U>,Arrow.Code<U>,
    Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
      Groups.GroupMapId(ast,rf),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf),
      Groups.group_image_code(ast,rf)),
    BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Bank.RealizedFormulaId<ast,rf>,Bank.RealizedSymbols(ast,rf),
      Bank.RealizedVocabVertices(ast,rf,attachments),
      Bank.RealizedVocabEdges(ast,rf,attachments),
      Bank.glued_bank_code(ast,rf,hnodup,attachments)),
    Bank.realized_meaning(ast,rf,attachments,U,authored),m)

# [proof->req~clafer-compile-realization~1]
def bank_model_to(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
        Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    inh: Structural.Inherits(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s),
    certs_disj: @+p: Bank.ExplicitId<ast,rf> ->
      Fan.DisjointCert<U,Fan.ast_member_count(ast,rf,Bank.explicit_val(ast,rf,p)),
        Graph.compose(
          Arity.Fan<Index.At(Fan.ast_member_count(ast,rf,Bank.explicit_val(ast,rf,p)))>,
          Index.At(Fan.ast_member_count(ast,rf,Bank.explicit_val(ast,rf,p))),
          Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          Vertex.Code<U>,Arrow.Code<U>,
          Fan.ast_fan_binding(ast,rf,Bank.explicit_val(ast,rf,p)),
          Bridge.interpret_ast_code(ast,rf,U,s))>,
    bcts_fld: @+p: Bank.FieldId<ast,rf> ->
      GroupSemantics.BatchChildTyped(EffCore.entry_count(ast),U,
        CompileFamily.family_code(ast,rf),s,Bank.field_val(ast,rf,p)),
    certs_fld: @+p: Bank.FieldId<ast,rf> ->
      FieldCert<ast,rf,U,p,
        GroupSemantics.ast_group_diagram(ast,rf,U,s,Bank.field_val(ast,rf,p))>,
    hm1: RealizedBankIsModel(ast,rf,hnodup,attachments,U,authored,Bridge.interpret_ast_code(ast,rf,U,s)),
    hm2: RealizedBankIsModel(ast,rf,hnodup,attachments,U,authored,Bridge.interpret_ast_code(ast,rf,U,s))) ->
    (CompleteBankIsModel(ast,rf,hnodup,attachments,U,authored,Bridge.interpret_ast_code(ast,rf,U,s)) &
     (InhCore.Abstracts(EffCore.entry_count(ast),U,InhCore.of_ast(ast,rf),s) &
      (@+p: Bank.FieldId<ast,rf> ->
        GroupSupport.Holds(EffCore.entry_count(ast),U,
          CompileFamily.family_code(ast,rf),s,Bank.field_val(ast,rf,p))))):
  (Bank.bank_to_complete_model(ast,rf,hnodup,attachments,U,authored,
     Bridge.interpret_ast_code(ast,rf,U,s),hm1),
   (abstract_to(ast,rf,attachments,U,authored,s,inh,
      p => Bank.bank_formula_declared(ast,rf,hnodup,attachments,
        Bank.FromAbstract{p,False{}},
        Bank.abstract_formula(ast,rf,attachments,p,False{}),{==},
        Vertex.Code<U>,Arrow.Code<U>,
        Bank.realized_meaning(ast,rf,attachments,U,authored),
        Bridge.interpret_ast_code(ast,rf,U,s),hm2),
      certs_disj),
    p => field_cert_to(ast,rf,U,s,p,bcts_fld(p),certs_fld(p))))

# [proof->req~clafer-compile-realization~1]
def bank_model_of(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
        Vertex.Code<U>,Arrow.Code<U>> -> Type,
    authored_ext: Diagram.Extensional(CompileInput.ConstraintId<ast>,
      Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
      Vertex.Code<U>,Arrow.Code<U>,authored),
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    adms_abs: Structural.Copies(4n,Structural.Admitted(EffCore.entry_count(ast),U,s)),
    bcts_fld: @+p: Bank.FieldId<ast,rf> ->
      GroupSemantics.BatchChildTyped(EffCore.entry_count(ast),U,
        CompileFamily.family_code(ast,rf),s,Bank.field_val(ast,rf,p)),
    ho: CompleteBankIsModel(ast,rf,hnodup,attachments,U,authored,Bridge.interpret_ast_code(ast,rf,U,s)),
    ha: InhCore.Abstracts(EffCore.entry_count(ast),U,InhCore.of_ast(ast,rf),s),
    hf: @+p: Bank.FieldId<ast,rf> ->
      GroupSupport.Holds(EffCore.entry_count(ast),U,
        CompileFamily.family_code(ast,rf),s,Bank.field_val(ast,rf,p))) ->
    RealizedBankIsModel(ast,rf,hnodup,attachments,U,authored,Bridge.interpret_ast_code(ast,rf,U,s)):
  Bank.bank_model_of_parts(ast,rf,hnodup,attachments,
    Vertex.Code<U>,Arrow.Code<U>,
    Bank.realized_meaning(ast,rf,attachments,U,authored),
    Bank.realized_meaning_respects(ast,rf,attachments,U,authored,authored_ext),
    Bridge.interpret_ast_code(ast,rf,U,s),
    q => Bank.original_satisfaction_of(ast,rf,attachments,U,authored,
      Bridge.interpret_ast_code(ast,rf,U,s),
      Groups.complete_formula_at(ast,rf,hnodup,attachments,q),
      Bank.complete_formula_declared(ast,rf,hnodup,attachments,q,
        Groups.complete_formula_at(ast,rf,hnodup,attachments,q),{==},
        Vertex.Code<U>,Arrow.Code<U>,
        Groups.group_meaning(ast,rf,attachments,U,authored),
        Bridge.interpret_ast_code(ast,rf,U,s),ho)),
    abstract_of(ast,rf,attachments,U,authored,s,adms_abs,ha),
    p => field_of(ast,rf,attachments,U,authored,s,p,bcts_fld(p),hf(p)))

# ============================================================================
# Section 4: Local-Bank Bridge, AuthoredHolds, Correspondence & Whole Model
# ============================================================================

# Built-in formula satisfaction bridge for Groups.group_meaning (independent of authored).
def group_embed_builtin_sat_to(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
        Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +m: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),Vertex.Code<U>,Arrow.Code<U>>,
    +f: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,
      Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
    sat: FormulaSatisfaction.At(
      Groups.GroupSymbols(ast,rf),
      Groups.GroupVocabVertices(ast,rf,attachments),
      Groups.GroupVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Vertex.Code<U>,Arrow.Code<U>,
      Groups.group_meaning(ast,rf,attachments,U,authored),m,
      Groups.promote(ast,rf,attachments,Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        Compile.embed_builtin_formula(ast,rf,attachments,f)))) ->
    FormulaSatisfaction.At(
      Builtin.Symbol,Arity.vertices,Arity.edges,
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),m,f):
  match f:
    case Formula.Formula{p,b}:
      +p: Builtin.Symbol = p
      +b: Graph.Code<Arity.vertices(p),Arity.edges(p),Occurrence.At(ast),Groups.GroupMapId(ast,rf)> = b
      Extension.recover_forward(Groups.GroupExtraSymbol(ast,rf),
        Groups.group_extra_vertices(ast,rf,attachments),
        Groups.group_extra_edges(ast,rf,attachments),
        Vertex.Code<U>,Arrow.Code<U>,
        Concrete.Meaning(U),Groups.group_extra_meaning(ast,rf,attachments,U,authored),
        Concrete.respects(U),p,
        Graph.compose(Arity.vertices(p),Arity.edges(p),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          Vertex.Code<U>,Arrow.Code<U>,b,m),
        VocabMeaning.satisfies_forward(
          Groups.GroupSymbols(ast,rf),
          Groups.GroupVocabVertices(ast,rf,attachments),
          Groups.GroupVocabEdges(ast,rf,attachments),
          Extension.include(Groups.GroupExtraSymbol(ast,rf)),
          Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          Vertex.Code<U>,Arrow.Code<U>,
          Groups.group_vocabulary_code(ast,rf,attachments),
          Groups.group_meaning(ast,rf,attachments,U,authored),
          p,b,m,sat))

def group_embed_builtin_sat_of(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
        Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +m: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),Vertex.Code<U>,Arrow.Code<U>>,
    +f: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,
      Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
    sat: FormulaSatisfaction.At(
      Builtin.Symbol,Arity.vertices,Arity.edges,
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),m,f)) ->
    FormulaSatisfaction.At(
      Groups.GroupSymbols(ast,rf),
      Groups.GroupVocabVertices(ast,rf,attachments),
      Groups.GroupVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Vertex.Code<U>,Arrow.Code<U>,
      Groups.group_meaning(ast,rf,attachments,U,authored),m,
      Groups.promote(ast,rf,attachments,Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        Compile.embed_builtin_formula(ast,rf,attachments,f))):
  match f:
    case Formula.Formula{p,b}:
      +p: Builtin.Symbol = p
      +b: Graph.Code<Arity.vertices(p),Arity.edges(p),Occurrence.At(ast),Groups.GroupMapId(ast,rf)> = b
      VocabMeaning.satisfies_backward(
        Groups.GroupSymbols(ast,rf),
        Groups.GroupVocabVertices(ast,rf,attachments),
        Groups.GroupVocabEdges(ast,rf,attachments),
        Extension.include(Groups.GroupExtraSymbol(ast,rf)),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        Vertex.Code<U>,Arrow.Code<U>,
        Groups.group_vocabulary_code(ast,rf,attachments),
        Groups.group_meaning(ast,rf,attachments,U,authored),
        p,b,m,
        Extension.recover_backward(Groups.GroupExtraSymbol(ast,rf),
          Groups.group_extra_vertices(ast,rf,attachments),
          Groups.group_extra_edges(ast,rf,attachments),
          Vertex.Code<U>,Arrow.Code<U>,
          Concrete.Meaning(U),Groups.group_extra_meaning(ast,rf,attachments,U,authored),
          Concrete.respects(U),p,
          Graph.compose(Arity.vertices(p),Arity.edges(p),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
            Vertex.Code<U>,Arrow.Code<U>,b,m),
          sat))

# Local-bank extraction from CompleteBankIsModel / RealizedBankIsModel / GluedRealizedIsModel.
def local_model_from_complete_bank(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
        Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    hm: CompleteBankIsModel(ast,rf,hnodup,attachments,U,authored,Bridge.interpret_ast_code(ast,rf,U,s))) ->
    Bridge.LocalIsModel(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),
      Interpret.interpret_code(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s)):
  +n: Nat = EffCore.entry_count(ast)
  +m: EffCore.Core<n> = EffCore.erase_code(ast,rf)
  Bridge.local_is_model_of_ids(n,U,m,Interpret.interpret_code(n,U,m,s),
    id_core =>
      +id_ast: LocalId.LocalId<Occurrence.At(ast),CompileFamily.family_code(ast,rf)> =
        Bridge.core_to_ast_local_id(ast,rf,id_core)
      +f_ast: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,
        Occurrence.At(ast),Groups.GroupMapId(ast,rf)> =
        LocalBank.formula_at(Occurrence.At(ast),CompileFamily.root_at(ast,rf),Bridge.ast_row_fn(ast),id_ast)
      +f_core_mid: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,
        Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),EffCore.core_family(n,m)>> =
        Bridge.local_formula(n,m,Bridge.ast_to_core_local_id(ast,rf,id_ast))
      +f_core: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,
        Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),EffCore.core_family(n,m)>> =
        Bridge.local_formula(n,m,id_core)
      +tf_ast: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>> =
        Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,
          Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          Vertex.Code<U>,Arrow.Code<U>,f_ast,Bridge.interpret_ast_code(ast,rf,U,s))
      +tf_core: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>> =
        Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,
          Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),EffCore.core_family(n,m)>,
          Vertex.Code<U>,Arrow.Code<U>,f_core,Interpret.interpret_code(n,U,m,s))
      same12: Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>,tf_ast,tf_core) =
        FormulaEquality.trans(Builtin.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>,
          tf_ast,
          Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,
            Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),EffCore.core_family(n,m)>,
            Vertex.Code<U>,Arrow.Code<U>,f_core_mid,Interpret.interpret_code(n,U,m,s)),
          tf_core,
          Bridge.ast_core_local_translated_same(ast,rf,U,s,id_ast),
          Bridge.core_roundtrip_translated_same(ast,rf,U,s,id_core))
      Bridge.translated_formula_sat_of(Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),EffCore.core_family(n,m)>,U,
        Interpret.interpret_code(n,U,m,s),f_core,
        FormulaSatisfaction.transport(Builtin.Symbol,Arity.vertices,Arity.edges,
          Vertex.Code<U>,Arrow.Code<U>,Vertex.Code<U>,Arrow.Code<U>,
          Concrete.Meaning(U),Concrete.respects(U),
          Graph.identity(Vertex.Code<U>,Arrow.Code<U>),
          tf_ast,tf_core,
          Bridge.translated_formula_live(Occurrence.At(ast),Groups.GroupMapId(ast,rf),U,
            Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
              CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
            Bridge.interpret_ast_code(ast,rf,U,s),
            Bridge.interpret_ast_graph_valid(ast,rf,U,s),
            f_ast,Bridge.ast_local_formula_valid(ast,rf,id_ast)),
          same12,
          Bridge.translated_formula_sat_to(Occurrence.At(ast),Groups.GroupMapId(ast,rf),U,
            Bridge.interpret_ast_code(ast,rf,U,s),f_ast,
            group_embed_builtin_sat_to(ast,rf,attachments,U,authored,
              Bridge.interpret_ast_code(ast,rf,U,s),f_ast,
              Bank.complete_formula_declared(ast,rf,hnodup,attachments,
                Inl{Inl{id_ast}},
                Groups.promote(ast,rf,attachments,Occurrence.At(ast),Groups.GroupMapId(ast,rf),
                  Compile.embed_builtin_formula(ast,rf,attachments,f_ast)),
                {==},Vertex.Code<U>,Arrow.Code<U>,
                Groups.group_meaning(ast,rf,attachments,U,authored),
                Bridge.interpret_ast_code(ast,rf,U,s),hm))))))

def local_model_from_realized_bank(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
        Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    hm: RealizedBankIsModel(ast,rf,hnodup,attachments,U,authored,Bridge.interpret_ast_code(ast,rf,U,s))) ->
    Bridge.LocalIsModel(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),
      Interpret.interpret_code(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s)):
  local_model_from_complete_bank(ast,rf,hnodup,attachments,U,authored,s,
    Bank.bank_to_complete_model(ast,rf,hnodup,attachments,U,authored,
      Bridge.interpret_ast_code(ast,rf,U,s),hm))

def local_model_from_glued(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
        Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    hm: GluedRealizedIsModel(ast,rf,hnodup,attachments,U,authored,Bank.descend(ast,rf,U,s))) ->
    Bridge.LocalIsModel(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),
      Interpret.interpret_code(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s)):
  local_model_from_realized_bank(ast,rf,hnodup,attachments,U,authored,s,
    Bank.glued_model_descend_to(ast,rf,hnodup,attachments,U,
      Bank.realized_meaning(ast,rf,attachments,U,authored),s,hm))

def glued_models_to_local_vec(+k: Nat, +ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
        Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    hms: Structural.Copies(k,GluedRealizedIsModel(ast,rf,hnodup,attachments,U,authored,Bank.descend(ast,rf,U,s)))) ->
    Structural.Copies(k,Bridge.LocalIsModel(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),
      Interpret.interpret_code(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s))):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match hms:
        case (hm,rest):
          (local_model_from_glued(ast,rf,hnodup,attachments,U,authored,s,hm),
           glued_models_to_local_vec(p,ast,rf,hnodup,attachments,U,authored,s,rest))

def ast_local_sat_of_core_model(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
        Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    lm: Bridge.LocalIsModel(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),
      Interpret.interpret_code(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s)),
    +id_ast: LocalId.LocalId<Occurrence.At(ast),CompileFamily.family_code(ast,rf)>) ->
    FormulaSatisfaction.At(
      Groups.GroupSymbols(ast,rf),
      Groups.GroupVocabVertices(ast,rf,attachments),
      Groups.GroupVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Vertex.Code<U>,Arrow.Code<U>,
      Groups.group_meaning(ast,rf,attachments,U,authored),
      Bridge.interpret_ast_code(ast,rf,U,s),
      Groups.promote(ast,rf,attachments,Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        Compile.formula_at(ast,rf,hnodup,attachments,Inl{id_ast}))):
  +n: Nat = EffCore.entry_count(ast)
  +m: EffCore.Core<n> = EffCore.erase_code(ast,rf)
  +id_core: LocalId.LocalId<Occurrence.At(ast),EffCore.core_family(n,m)> =
    Bridge.ast_to_core_local_id(ast,rf,id_ast)
  +f_ast: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,
    Occurrence.At(ast),Groups.GroupMapId(ast,rf)> =
    LocalBank.formula_at(Occurrence.At(ast),CompileFamily.root_at(ast,rf),Bridge.ast_row_fn(ast),id_ast)
  +f_core: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,
    Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),EffCore.core_family(n,m)>> =
    Bridge.local_formula(n,m,id_core)
  +tf_ast: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>> =
    Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Vertex.Code<U>,Arrow.Code<U>,f_ast,Bridge.interpret_ast_code(ast,rf,U,s))
  +tf_core: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>> =
    Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),EffCore.core_family(n,m)>,
      Vertex.Code<U>,Arrow.Code<U>,f_core,Interpret.interpret_code(n,U,m,s))
  group_embed_builtin_sat_of(ast,rf,attachments,U,authored,
    Bridge.interpret_ast_code(ast,rf,U,s),f_ast,
    Bridge.translated_formula_sat_of(Occurrence.At(ast),Groups.GroupMapId(ast,rf),U,
      Bridge.interpret_ast_code(ast,rf,U,s),f_ast,
      FormulaSatisfaction.transport(Builtin.Symbol,Arity.vertices,Arity.edges,
        Vertex.Code<U>,Arrow.Code<U>,Vertex.Code<U>,Arrow.Code<U>,
        Concrete.Meaning(U),Concrete.respects(U),
        Graph.identity(Vertex.Code<U>,Arrow.Code<U>),
        tf_core,tf_ast,
        Bridge.translated_formula_live(Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),EffCore.core_family(n,m)>,U,
          LocalBank.graph(Occurrence.At(ast),EffCore.core_family(n,m)),
          Interpret.interpret_code(n,U,m,s),
          Interpret.interpret_graph_valid(n,U,m,s),
          f_core,Bridge.local_formula_valid(n,m,id_core)),
        FormulaEquality.sym(Builtin.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>,
          tf_ast,tf_core,Bridge.ast_core_local_translated_same(ast,rf,U,s,id_ast)),
        Bridge.translated_formula_sat_to(Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),EffCore.core_family(n,m)>,U,
          Interpret.interpret_code(n,U,m,s),f_core,
          Bridge.local_holds_at(n,U,m,Interpret.interpret_code(n,U,m,s),lm,id_core)))))

# [impl->req~clafer-compile-realization~1]
def AuthoredHolds(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
        Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>) -> Type:
  @+q: CompileInput.ConstraintId<ast> ->
    FormulaSatisfaction.At(
      Groups.GroupSymbols(ast,rf),
      Groups.GroupVocabVertices(ast,rf,attachments),
      Groups.GroupVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Vertex.Code<U>,Arrow.Code<U>,
      Groups.group_meaning(ast,rf,attachments,U,authored),
      Bridge.interpret_ast_code(ast,rf,U,s),
      Groups.promote(ast,rf,attachments,Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        Compile.formula_at(ast,rf,hnodup,attachments,Inr{q})))

def authored_holds_of_complete(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
        Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    ho: CompleteBankIsModel(ast,rf,hnodup,attachments,U,authored,Bridge.interpret_ast_code(ast,rf,U,s))) ->
    AuthoredHolds(ast,rf,hnodup,attachments,U,authored,s):
  q =>
    Bank.complete_formula_declared(ast,rf,hnodup,attachments,
      Inl{Inr{q}},
      Groups.promote(ast,rf,attachments,Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        Compile.formula_at(ast,rf,hnodup,attachments,Inr{q})),
      {==},Vertex.Code<U>,Arrow.Code<U>,
      Groups.group_meaning(ast,rf,attachments,U,authored),
      Bridge.interpret_ast_code(ast,rf,U,s),ho)

# Complete-bank model constructor (base obligations without realized field groups) and glued field refutation bridge.
def complete_bank_model_of_orig(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
        Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    lm: Bridge.LocalIsModel(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),
      Interpret.interpret_code(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s)),
    hc: AuthoredHolds(ast,rf,hnodup,attachments,U,authored,s),
    +q: Compile.FormulaId(ast,rf)) ->
    FormulaSatisfaction.At(
      Groups.GroupSymbols(ast,rf),
      Groups.GroupVocabVertices(ast,rf,attachments),
      Groups.GroupVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Vertex.Code<U>,Arrow.Code<U>,
      Groups.group_meaning(ast,rf,attachments,U,authored),
      Bridge.interpret_ast_code(ast,rf,U,s),
      Groups.promote(ast,rf,attachments,Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        Compile.formula_at(ast,rf,hnodup,attachments,q))):
  match q:
    case Inl{l}:
      ast_local_sat_of_core_model(ast,rf,hnodup,attachments,U,authored,s,lm,l)
    case Inr{c}:
      hc(c)

def complete_bank_model_of_dec(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
        Vertex.Code<U>,Arrow.Code<U>> -> Type,
    authored_ext: Diagram.Extensional(CompileInput.ConstraintId<ast>,
      Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
      Vertex.Code<U>,Arrow.Code<U>,authored),
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    lm: Bridge.LocalIsModel(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),
      Interpret.interpret_code(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s)),
    hc: AuthoredHolds(ast,rf,hnodup,attachments,U,authored,s),
    bcts_grp: @+gid: Groups.GroupId(ast,rf) ->
      GroupSemantics.BatchChildTyped(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,
        GroupSupport.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,rf),gid)),
    hg_conc: @+gid: Groups.GroupId(ast,rf) ->
      GroupSupport.Holds(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,
        GroupSupport.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,rf),gid)),
    +sym: Groups.GroupSymbols(ast,rf),
    +b: Graph.Code<Groups.GroupVocabVertices(ast,rf,attachments)(sym),
      Groups.GroupVocabEdges(ast,rf,attachments)(sym),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
    pre: Groups.CompleteDecomposition(ast,rf,hnodup,attachments,sym,b)) ->
    Semantics.CodeSatisfies(
      Groups.GroupSymbols(ast,rf),
      Groups.GroupVocabVertices(ast,rf,attachments),
      Groups.GroupVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Vertex.Code<U>,Arrow.Code<U>,
      Groups.group_meaning(ast,rf,attachments,U,authored),sym,b,
      Bridge.interpret_ast_code(ast,rf,U,s)):
  match pre:
    case Inl{(q,same)}:
      +q: Compile.FormulaId(ast,rf) = q
      +f: Formula.Code<Groups.GroupSymbols(ast,rf),Groups.GroupVocabVertices(ast,rf,attachments),
        Groups.GroupVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)> =
        Groups.complete_formula_at(ast,rf,hnodup,attachments,Inl{q})
      FormulaSatisfaction.transport(
        Groups.GroupSymbols(ast,rf),
        Groups.GroupVocabVertices(ast,rf,attachments),
        Groups.GroupVocabEdges(ast,rf,attachments),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        Vertex.Code<U>,Arrow.Code<U>,
        Groups.group_meaning(ast,rf,attachments,U,authored),
        GroupSemantics.group_meaning_respects(ast,rf,attachments,U,authored,authored_ext),
        Bridge.interpret_ast_code(ast,rf,U,s),f,Formula.Formula{sym,b},
        Groups.bank_at_to_live(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          Groups.CompleteFormulaId(ast,rf),Groups.GroupSymbols(ast,rf),
          Groups.GroupVocabVertices(ast,rf,attachments),Groups.GroupVocabEdges(ast,rf,attachments),
          Groups.group_vocab_arity(ast,rf,attachments),
          Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
            CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
          Groups.complete_bank(ast,rf,hnodup,attachments),Inl{q},f,{==},
          Groups.complete_admitted(ast,rf,hnodup,attachments)(Inl{q})),
        same,
        complete_bank_model_of_orig(ast,rf,hnodup,attachments,U,authored,s,lm,hc,q))
    case Inr{(gid,same)}:
      +gid: Groups.GroupId(ast,rf) = gid
      +f: Formula.Code<Groups.GroupSymbols(ast,rf),Groups.GroupVocabVertices(ast,rf,attachments),
        Groups.GroupVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)> =
        Groups.generated_group(ast,rf,attachments,gid)
      FormulaSatisfaction.transport(
        Groups.GroupSymbols(ast,rf),
        Groups.GroupVocabVertices(ast,rf,attachments),
        Groups.GroupVocabEdges(ast,rf,attachments),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        Vertex.Code<U>,Arrow.Code<U>,
        Groups.group_meaning(ast,rf,attachments,U,authored),
        GroupSemantics.group_meaning_respects(ast,rf,attachments,U,authored,authored_ext),
        Bridge.interpret_ast_code(ast,rf,U,s),f,Formula.Formula{sym,b},
        Groups.bank_at_to_live(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          Groups.CompleteFormulaId(ast,rf),Groups.GroupSymbols(ast,rf),
          Groups.GroupVocabVertices(ast,rf,attachments),Groups.GroupVocabEdges(ast,rf,attachments),
          Groups.group_vocab_arity(ast,rf,attachments),
          Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
            CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
          Groups.complete_bank(ast,rf,hnodup,attachments),Inr{gid},f,{==},
          Groups.complete_admitted(ast,rf,hnodup,attachments)(Inr{gid})),
        same,
        GroupSemantics.generated_group_of(ast,rf,attachments,U,authored,s,gid,bcts_grp(gid),hg_conc(gid)))

def complete_bank_model_of_step(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
        Vertex.Code<U>,Arrow.Code<U>> -> Type,
    authored_ext: Diagram.Extensional(CompileInput.ConstraintId<ast>,
      Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
      Vertex.Code<U>,Arrow.Code<U>,authored),
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    lm: Bridge.LocalIsModel(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),
      Interpret.interpret_code(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s)),
    hc: AuthoredHolds(ast,rf,hnodup,attachments,U,authored,s),
    bcts_grp: @+gid: Groups.GroupId(ast,rf) ->
      GroupSemantics.BatchChildTyped(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,
        GroupSupport.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,rf),gid)),
    hg_conc: @+gid: Groups.GroupId(ast,rf) ->
      GroupSupport.Holds(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,
        GroupSupport.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,rf),gid)),
    +sym: Groups.GroupSymbols(ast,rf),
    +b: Graph.Code<Groups.GroupVocabVertices(ast,rf,attachments)(sym),
      Groups.GroupVocabEdges(ast,rf,attachments)(sym),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
    dec: Diagram.Declared(
      Groups.GroupSymbols(ast,rf),
      Groups.GroupVocabVertices(ast,rf,attachments),
      Groups.GroupVocabEdges(ast,rf,attachments),
      Groups.group_vocab_arity(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        Groups.CompleteFormulaId(ast,rf),Groups.GroupSymbols(ast,rf),
        Groups.GroupVocabVertices(ast,rf,attachments),Groups.GroupVocabEdges(ast,rf,attachments),
        Groups.complete_bank(ast,rf,hnodup,attachments)),
      sym,b)) ->
    Semantics.CodeSatisfies(
      Groups.GroupSymbols(ast,rf),
      Groups.GroupVocabVertices(ast,rf,attachments),
      Groups.GroupVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Vertex.Code<U>,Arrow.Code<U>,
      Groups.group_meaning(ast,rf,attachments,U,authored),sym,b,
      Bridge.interpret_ast_code(ast,rf,U,s)):
  match dec:
    case (bv,mem):
      complete_bank_model_of_dec(ast,rf,hnodup,attachments,U,authored,authored_ext,s,lm,hc,bcts_grp,hg_conc,
        sym,b,Groups.complete_declarations_to(ast,rf,hnodup,attachments,sym,b,mem))

def complete_bank_model_of(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
        Vertex.Code<U>,Arrow.Code<U>> -> Type,
    authored_ext: Diagram.Extensional(CompileInput.ConstraintId<ast>,
      Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
      Vertex.Code<U>,Arrow.Code<U>,authored),
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    lm: Bridge.LocalIsModel(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),
      Interpret.interpret_code(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s)),
    hc: AuthoredHolds(ast,rf,hnodup,attachments,U,authored,s),
    bcts_grp: @+gid: Groups.GroupId(ast,rf) ->
      GroupSemantics.BatchChildTyped(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,
        GroupSupport.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,rf),gid)),
    hg_conc: @+gid: Groups.GroupId(ast,rf) ->
      GroupSupport.Holds(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,
        GroupSupport.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,rf),gid))) ->
    CompleteBankIsModel(ast,rf,hnodup,attachments,U,authored,Bridge.interpret_ast_code(ast,rf,U,s)):
  sym => b => dec =>
    complete_bank_model_of_step(ast,rf,hnodup,attachments,U,authored,authored_ext,s,lm,hc,bcts_grp,hg_conc,sym,b,dec)

def glued_field_nonempty_child(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
        Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    +p: Bank.FieldId<ast,rf>,
    +x: U,
    hx: Structural.InHead(EffCore.entry_count(ast),U,s,Bank.field_val(ast,rf,p),x),
    +k: Nat, +u: Builtin.Upper,
    +hr: {Defaults.group_range(Syntax.effective_group(Family.group(Occurrence.At(ast),
            CompileFamily.row_at(ast,Bank.field_val(ast,rf,p))))) == Builtin.Range{1n+k,u} : Builtin.Range},
    hm: GluedRealizedIsModel(ast,rf,hnodup,attachments,U,authored,Bank.descend(ast,rf,U,s))) ->
    GroupSupport.ChildObjectsFiber<EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,Bank.field_val(ast,rf,p),x>:
  field_meaning_nonempty_child(ast,rf,U,s,p,x,hx,k,u,hr,
    Bank.bank_formula_declared(ast,rf,hnodup,attachments,
      Bank.FromField{p},Bank.field_formula(ast,rf,attachments,p),{==},
      Vertex.Code<U>,Arrow.Code<U>,
      Bank.realized_meaning(ast,rf,attachments,U,authored),
      Bridge.interpret_ast_code(ast,rf,U,s),
      Bank.glued_model_descend_to(ast,rf,hnodup,attachments,U,
        Bank.realized_meaning(ast,rf,attachments,U,authored),s,hm)))

def correspondence_to_group_at(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    +d: Occurrence.At(ast),
    +hd: {InhCore.explicit_abstract_at(EffCore.entry_count(ast),InhCore.of_ast(ast,rf),d) == False{} : Bool},
    +abs_flag: Bool,
    +habs: {Family.abstract(Occurrence.At(ast),CompileFamily.row_at(ast,d)) == abs_flag : Bool},
    bct: GroupSemantics.BatchChildTyped(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d),
    certs_fld: @+p: Bank.FieldId<ast,rf> ->
      FieldCert<ast,rf,U,p,GroupSemantics.ast_group_diagram(ast,rf,U,s,Bank.field_val(ast,rf,p))>,
    certs_grp: @+gid: Groups.GroupId(ast,rf) ->
      GroupSemantics.Certificate<Occurrence.At(ast),U,CompileFamily.family_code(ast,rf),gid,
        GroupSemantics.ast_group_diagram(ast,rf,U,s,
          GroupSupport.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,rf),gid))>) ->
    GroupSupport.Holds(EffCore.entry_count(ast),U,
      EffCore.core_family(EffCore.entry_count(ast),EffCore.erase_code(ast,rf)),s,d):
  match abs_flag:
    case False{}:
      +gid: Groups.GroupId(ast,rf) = GroupSupport.GroupId{d,habs}
      ast_holds_to_core_holds(ast,rf,U,s,d,
        GroupSemantics.generated_group_cert_to(ast,rf,U,s,gid,bct,certs_grp(gid)))
    case True{}:
      +fid: Bank.FieldId<ast,rf> = Bank.FieldId{d,habs,hd}
      ast_holds_to_core_holds(ast,rf,U,s,d,
        field_cert_to(ast,rf,U,s,fid,bct,certs_fld(fid)))

# [proof->req~clafer-compile-realization~1]
def correspondence_to(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
        Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    selected: InhCore.Selected(EffCore.entry_count(ast),InhCore.of_ast(ast,rf)),
    typeds_main: Structural.Copies(5n,Structural.Typed(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s)),
    typeds_p: Structural.Copies(12n,Structural.Typed(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s)),
    typeds_r: Structural.Copies(12n,Structural.Typed(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s)),
    adms: Structural.Copies(8n,Structural.Admitted(EffCore.entry_count(ast),U,s)),
    bch: Interpret.BatchContainsHeads(EffCore.entry_count(ast),U,s),
    bcts: @+d: Occurrence.At(ast) ->
      GroupSemantics.BatchChildTyped(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d),
    certs_disj: @+p: Bank.ExplicitId<ast,rf> ->
      Fan.DisjointCert<U,Fan.ast_member_count(ast,rf,Bank.explicit_val(ast,rf,p)),
        Graph.compose(
          Arity.Fan<Index.At(Fan.ast_member_count(ast,rf,Bank.explicit_val(ast,rf,p)))>,
          Index.At(Fan.ast_member_count(ast,rf,Bank.explicit_val(ast,rf,p))),
          Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          Vertex.Code<U>,Arrow.Code<U>,
          Fan.ast_fan_binding(ast,rf,Bank.explicit_val(ast,rf,p)),
          Bridge.interpret_ast_code(ast,rf,U,s))>,
    certs_fld: @+p: Bank.FieldId<ast,rf> ->
      FieldCert<ast,rf,U,p,GroupSemantics.ast_group_diagram(ast,rf,U,s,Bank.field_val(ast,rf,p))>,
    certs_grp: @+gid: Groups.GroupId(ast,rf) ->
      GroupSemantics.Certificate<Occurrence.At(ast),U,CompileFamily.family_code(ast,rf),gid,
        GroupSemantics.ast_group_diagram(ast,rf,U,s,
          GroupSupport.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,rf),gid))>,
    hms_main: Structural.Copies(5n,GluedRealizedIsModel(ast,rf,hnodup,attachments,U,authored,Bank.descend(ast,rf,U,s))),
    hms_p: Structural.Copies(6n,GluedRealizedIsModel(ast,rf,hnodup,attachments,U,authored,Bank.descend(ast,rf,U,s))),
    hms_r: Structural.Copies(6n,GluedRealizedIsModel(ast,rf,hnodup,attachments,U,authored,Bank.descend(ast,rf,U,s))),
    hm_inh: GluedRealizedIsModel(ast,rf,hnodup,attachments,U,authored,Bank.descend(ast,rf,U,s)),
    hm_auth: GluedRealizedIsModel(ast,rf,hnodup,attachments,U,authored,Bank.descend(ast,rf,U,s)),
    hm_cov: GluedRealizedIsModel(ast,rf,hnodup,attachments,U,authored,Bank.descend(ast,rf,U,s))) ->
    (Bridge.LocalConditions(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s) &
     (AuthoredHolds(ast,rf,hnodup,attachments,U,authored,s) &
      (InhCore.Abstracts(EffCore.entry_count(ast),U,InhCore.of_ast(ast,rf),s) &
       InhCore.Groups(EffCore.entry_count(ast),U,InhCore.of_ast(ast,rf),s)))):
  +n: Nat = EffCore.entry_count(ast)
  +e: EffCore.Core<n> = EffCore.erase_code(ast,rf)
  (InhLocal.local_model_to(n,U,InhCore.of_ast(ast,rf),s,selected,
     typeds_main,typeds_p,typeds_r,adms,bch,
     glued_models_to_local_vec(5n,ast,rf,hnodup,attachments,U,authored,s,hms_main),
     glued_models_to_local_vec(6n,ast,rf,hnodup,attachments,U,authored,s,hms_p),
     glued_models_to_local_vec(6n,ast,rf,hnodup,attachments,U,authored,s,hms_r)),
   (authored_holds_of_complete(ast,rf,hnodup,attachments,U,authored,s,
      Bank.bank_to_complete_model(ast,rf,hnodup,attachments,U,authored,
        Bridge.interpret_ast_code(ast,rf,U,s),
        Bank.glued_model_descend_to(ast,rf,hnodup,attachments,U,
          Bank.realized_meaning(ast,rf,attachments,U,authored),s,hm_auth))),
    (abstract_to(ast,rf,attachments,U,authored,s,
       Bridge.backward_inherits(n,U,e,s,
         local_model_from_glued(ast,rf,hnodup,attachments,U,authored,s,hm_inh)),
       p => Bank.bank_formula_declared(ast,rf,hnodup,attachments,
         Bank.FromAbstract{p,False{}},
         Bank.abstract_formula(ast,rf,attachments,p,False{}),{==},
         Vertex.Code<U>,Arrow.Code<U>,
         Bank.realized_meaning(ast,rf,attachments,U,authored),
         Bridge.interpret_ast_code(ast,rf,U,s),
         Bank.glued_model_descend_to(ast,rf,hnodup,attachments,U,
           Bank.realized_meaning(ast,rf,attachments,U,authored),s,hm_cov)),
       certs_disj),
     d => hd =>
       correspondence_to_group_at(ast,rf,U,s,d,hd,
         Family.abstract(Occurrence.At(ast),CompileFamily.row_at(ast,d)),{==},
         bcts(d),certs_fld,certs_grp))))

# Backward correspondence (correspondence_of): Selected + LocalConditions + AuthoredHolds + Abstracts + Groups -> GluedRealizedIsModel.
def selected_concrete_not_explicit_step(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +d: Occurrence.At(ast),
    +hconc: {Family.abstract(Occurrence.At(ast),CompileFamily.row_at(ast,d)) == False{} : Bool},
    +flag: Bool,
    +hflag: {InhCore.explicit_abstract_at(EffCore.entry_count(ast),InhCore.of_ast(ast,rf),d) == flag : Bool},
    selected: InhCore.Selected(EffCore.entry_count(ast),InhCore.of_ast(ast,rf))) ->
    {InhCore.explicit_abstract_at(EffCore.entry_count(ast),InhCore.of_ast(ast,rf),d) == False{} : Bool}:
  match flag:
    case False{}: hflag
    case True{}:
      match selected:
        case (exp_ok,rest):
          +n: Nat = EffCore.entry_count(ast)
          +e: EffCore.Core<n> = EffCore.erase_code(ast,rf)
          +habs_core: {EffCore.row_abstract(n,e,d) == True{} : Bool} =
            Bridge.data_pair_fst(
              {EffCore.row_abstract(n,e,d) == True{} : Bool},
              {EffCore.row_parent(n,e,d) == None{} : Maybe<&2,Occurrence.At(ast)>},
              exp_ok(d,hflag))
          +habs_eq: {EffCore.row_abstract(n,e,d) == Family.abstract(Occurrence.At(ast),CompileFamily.row_at(ast,d)) : Bool} =
            Equal.cong(Family.Row<Occurrence.At(ast)>,Bool,Family.abstract(Occurrence.At(ast)),
              EffCore.row_at(n,e,d),CompileFamily.row_at(ast,d),EffCore.erase_row_eq(ast,rf,d))
          Index.absurd(
            {InhCore.explicit_abstract_at(n,InhCore.of_ast(ast,rf),d) == False{} : Bool},
            Logic.false_true(
              Equal.trans(Bool,False{},Family.abstract(Occurrence.At(ast),CompileFamily.row_at(ast,d)),True{},
                Equal.sym(Bool,Family.abstract(Occurrence.At(ast),CompileFamily.row_at(ast,d)),False{},hconc),
                Equal.trans(Bool,Family.abstract(Occurrence.At(ast),CompileFamily.row_at(ast,d)),
                  EffCore.row_abstract(n,e,d),True{},
                  Equal.sym(Bool,EffCore.row_abstract(n,e,d),
                    Family.abstract(Occurrence.At(ast),CompileFamily.row_at(ast,d)),habs_eq),
                  habs_core))))

def selected_concrete_not_explicit(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    selected: InhCore.Selected(EffCore.entry_count(ast),InhCore.of_ast(ast,rf)),
    +gid: Groups.GroupId(ast,rf)) ->
    {InhCore.explicit_abstract_at(EffCore.entry_count(ast),InhCore.of_ast(ast,rf),
       GroupSupport.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,rf),gid)) == False{} : Bool}:
  +d: Occurrence.At(ast) = GroupSupport.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,rf),gid)
  selected_concrete_not_explicit_step(ast,rf,d,
    GroupSupport.id_concrete(Occurrence.At(ast),CompileFamily.family_code(ast,rf),gid),
    InhCore.explicit_abstract_at(EffCore.entry_count(ast),InhCore.of_ast(ast,rf),d),{==},selected)

def adms_take4(-A: Type, xs: Structural.Copies(13n,A)) -> Structural.Copies(4n,A):
  match xs:
    case (a1,(a2,(a3,(a4,rest)))):
      (a1,(a2,(a3,(a4,Unit{}))))

def correspondence_of_at_id(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
        Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    selected: InhCore.Selected(EffCore.entry_count(ast),InhCore.of_ast(ast,rf)),
    typeds: Structural.Copies(3n,Structural.Typed(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s)),
    adms: Structural.Copies(13n,Structural.Admitted(EffCore.entry_count(ast),U,s)),
    bch: Interpret.BatchContainsHeads(EffCore.entry_count(ast),U,s),
    bdt1: Interpret.BatchDerefTargets(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s),
    bdt2: Interpret.BatchDerefTargets(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s),
    bcts: @+d: Occurrence.At(ast) ->
      GroupSemantics.BatchChildTyped(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d),
    locs: Structural.Copies(4n,Bridge.LocalConditions(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s)),
    hc: AuthoredHolds(ast,rf,hnodup,attachments,U,authored,s),
    ha: InhCore.Abstracts(EffCore.entry_count(ast),U,InhCore.of_ast(ast,rf),s),
    hg: InhCore.Groups(EffCore.entry_count(ast),U,InhCore.of_ast(ast,rf),s),
    +id: Bank.RealizedFormulaId<ast,rf>) ->
    FormulaSatisfaction.At(
      Bank.RealizedSymbols(ast,rf),
      Bank.RealizedVocabVertices(ast,rf,attachments),
      Bank.RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Vertex.Code<U>,Arrow.Code<U>,
      Bank.realized_meaning(ast,rf,attachments,U,authored),
      Bridge.interpret_ast_code(ast,rf,U,s),
      Bank.realized_formula_at(ast,rf,hnodup,attachments,id)):
  match id:
    case Bank.FromComplete{q}:
      match q:
        case Inl{q2}:
          match q2:
            case Inl{l}:
              +n: Nat = EffCore.entry_count(ast)
              Bank.original_satisfaction_of(ast,rf,attachments,U,authored,
                Bridge.interpret_ast_code(ast,rf,U,s),
                Groups.promote(ast,rf,attachments,Occurrence.At(ast),Groups.GroupMapId(ast,rf),
                  Compile.formula_at(ast,rf,hnodup,attachments,Inl{l})),
                ast_local_sat_of_core_model(ast,rf,hnodup,attachments,U,authored,s,
                  InhLocal.local_model(n,U,InhCore.of_ast(ast,rf),s,selected,typeds,adms,locs,bch,bdt1,bdt2),l))
            case Inr{c}:
              Bank.original_satisfaction_of(ast,rf,attachments,U,authored,
                Bridge.interpret_ast_code(ast,rf,U,s),
                Groups.promote(ast,rf,attachments,Occurrence.At(ast),Groups.GroupMapId(ast,rf),
                  Compile.formula_at(ast,rf,hnodup,attachments,Inr{c})),
                hc(c))
        case Inr{gid}:
          +d: Occurrence.At(ast) = GroupSupport.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,rf),gid)
          Bank.original_satisfaction_of(ast,rf,attachments,U,authored,
            Bridge.interpret_ast_code(ast,rf,U,s),
            Groups.generated_group(ast,rf,attachments,gid),
            GroupSemantics.generated_group_of(ast,rf,attachments,U,authored,s,gid,bcts(d),
              core_holds_to_ast_holds(ast,rf,U,s,d,
                hg(d,selected_concrete_not_explicit(ast,rf,selected,gid)))))
    case Bank.FromAbstract{p,disjoint}:
      abstract_of(ast,rf,attachments,U,authored,s,
        adms_take4(Structural.Admitted(EffCore.entry_count(ast),U,s),adms),ha)(p,disjoint)
    case Bank.FromField{p}:
      +d: Occurrence.At(ast) = Bank.field_val(ast,rf,p)
      field_of(ast,rf,attachments,U,authored,s,p,bcts(d),
        core_holds_to_ast_holds(ast,rf,U,s,d,hg(d,Bank.field_not_explicit(ast,rf,p))))

def correspondence_of_pre(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
        Vertex.Code<U>,Arrow.Code<U>> -> Type,
    authored_ext: Diagram.Extensional(CompileInput.ConstraintId<ast>,
      Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
      Vertex.Code<U>,Arrow.Code<U>,authored),
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    selected: InhCore.Selected(EffCore.entry_count(ast),InhCore.of_ast(ast,rf)),
    typeds: Structural.Copies(3n,Structural.Typed(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s)),
    adms: Structural.Copies(13n,Structural.Admitted(EffCore.entry_count(ast),U,s)),
    bch: Interpret.BatchContainsHeads(EffCore.entry_count(ast),U,s),
    bdt1: Interpret.BatchDerefTargets(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s),
    bdt2: Interpret.BatchDerefTargets(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s),
    bcts: @+d: Occurrence.At(ast) ->
      GroupSemantics.BatchChildTyped(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d),
    locs: Structural.Copies(4n,Bridge.LocalConditions(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s)),
    hc: AuthoredHolds(ast,rf,hnodup,attachments,U,authored,s),
    ha: InhCore.Abstracts(EffCore.entry_count(ast),U,InhCore.of_ast(ast,rf),s),
    hg: InhCore.Groups(EffCore.entry_count(ast),U,InhCore.of_ast(ast,rf),s),
    +sym: Bank.RealizedSymbols(ast,rf),
    +b: Graph.Code<Bank.RealizedVocabVertices(ast,rf,attachments)(sym),
      Bank.RealizedVocabEdges(ast,rf,attachments)(sym),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
    pre: Bank.GluedRealizedDecomposition(ast,rf,hnodup,attachments,sym,b)) ->
    Semantics.CodeSatisfies(
      Bank.RealizedSymbols(ast,rf),
      Bank.RealizedVocabVertices(ast,rf,attachments),
      Bank.RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Vertex.Code<U>,Arrow.Code<U>,
      Bank.realized_meaning(ast,rf,attachments,U,authored),sym,b,Bank.descend(ast,rf,U,s)):
  match pre:
    case (id,same):
      +id: Bank.RealizedFormulaId<ast,rf> = id
      +lbl: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),Occurrence.At(ast),Groups.GroupMapId(ast,rf)> =
        Groups.group_label(ast,rf)
      +f0: Formula.Code<Bank.RealizedSymbols(ast,rf),Bank.RealizedVocabVertices(ast,rf,attachments),
        Bank.RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)> =
        Bank.realized_formula_at(ast,rf,hnodup,attachments,id)
      +ft: Formula.Code<Bank.RealizedSymbols(ast,rf),Bank.RealizedVocabVertices(ast,rf,attachments),
        Bank.RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)> =
        Formula.translate(Bank.RealizedSymbols(ast,rf),Bank.RealizedVocabVertices(ast,rf,attachments),
          Bank.RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          Occurrence.At(ast),Groups.GroupMapId(ast,rf),f0,lbl)
      +gshape: Graph.Shape<Occurrence.At(ast),Groups.GroupMapId(ast,rf)> =
        Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
          Groups.GroupMapId(ast,rf),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf),
          Groups.group_image_code(ast,rf))
      +gbank: BankCode.Code<Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        Bank.RealizedFormulaId<ast,rf>,Bank.RealizedSymbols(ast,rf),
        Bank.RealizedVocabVertices(ast,rf,attachments),Bank.RealizedVocabEdges(ast,rf,attachments)> =
        Bank.glued_bank_code(ast,rf,hnodup,attachments)
      FormulaSatisfaction.transport(
        Bank.RealizedSymbols(ast,rf),
        Bank.RealizedVocabVertices(ast,rf,attachments),
        Bank.RealizedVocabEdges(ast,rf,attachments),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        Vertex.Code<U>,Arrow.Code<U>,
        Bank.realized_meaning(ast,rf,attachments,U,authored),
        Bank.realized_meaning_respects(ast,rf,attachments,U,authored,authored_ext),
        Bank.descend(ast,rf,U,s),ft,Formula.Formula{sym,b},
        Groups.bank_at_to_live(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          Bank.RealizedFormulaId<ast,rf>,Bank.RealizedSymbols(ast,rf),
          Bank.RealizedVocabVertices(ast,rf,attachments),Bank.RealizedVocabEdges(ast,rf,attachments),
          Bank.realized_vocab_arity(ast,rf,attachments),gshape,gbank,id,ft,{==},
          Bank.glued_admitted(ast,rf,hnodup,attachments)(id)),
        same,
        Groups.formula_translate_at_backward(
          Bank.RealizedSymbols(ast,rf),
          Bank.RealizedVocabVertices(ast,rf,attachments),
          Bank.RealizedVocabEdges(ast,rf,attachments),
          Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          Vertex.Code<U>,Arrow.Code<U>,
          Bank.realized_meaning(ast,rf,attachments,U,authored),
          f0,lbl,Bank.descend(ast,rf,U,s),
          correspondence_of_at_id(ast,rf,hnodup,attachments,U,authored,s,selected,
            typeds,adms,bch,bdt1,bdt2,bcts,locs,hc,ha,hg,id)))

def correspondence_of_step(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
        Vertex.Code<U>,Arrow.Code<U>> -> Type,
    authored_ext: Diagram.Extensional(CompileInput.ConstraintId<ast>,
      Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
      Vertex.Code<U>,Arrow.Code<U>,authored),
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    selected: InhCore.Selected(EffCore.entry_count(ast),InhCore.of_ast(ast,rf)),
    typeds: Structural.Copies(3n,Structural.Typed(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s)),
    adms: Structural.Copies(13n,Structural.Admitted(EffCore.entry_count(ast),U,s)),
    bch: Interpret.BatchContainsHeads(EffCore.entry_count(ast),U,s),
    bdt1: Interpret.BatchDerefTargets(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s),
    bdt2: Interpret.BatchDerefTargets(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s),
    bcts: @+d: Occurrence.At(ast) ->
      GroupSemantics.BatchChildTyped(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d),
    locs: Structural.Copies(4n,Bridge.LocalConditions(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s)),
    hc: AuthoredHolds(ast,rf,hnodup,attachments,U,authored,s),
    ha: InhCore.Abstracts(EffCore.entry_count(ast),U,InhCore.of_ast(ast,rf),s),
    hg: InhCore.Groups(EffCore.entry_count(ast),U,InhCore.of_ast(ast,rf),s),
    +sym: Bank.RealizedSymbols(ast,rf),
    +b: Graph.Code<Bank.RealizedVocabVertices(ast,rf,attachments)(sym),
      Bank.RealizedVocabEdges(ast,rf,attachments)(sym),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
    dec: Diagram.Declared(
      Bank.RealizedSymbols(ast,rf),
      Bank.RealizedVocabVertices(ast,rf,attachments),
      Bank.RealizedVocabEdges(ast,rf,attachments),
      Bank.realized_vocab_arity(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
        Groups.GroupMapId(ast,rf),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf),
        Groups.group_image_code(ast,rf)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        Bank.RealizedFormulaId<ast,rf>,Bank.RealizedSymbols(ast,rf),
        Bank.RealizedVocabVertices(ast,rf,attachments),Bank.RealizedVocabEdges(ast,rf,attachments),
        Bank.glued_bank_code(ast,rf,hnodup,attachments)),
      sym,b)) ->
    Semantics.CodeSatisfies(
      Bank.RealizedSymbols(ast,rf),
      Bank.RealizedVocabVertices(ast,rf,attachments),
      Bank.RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Vertex.Code<U>,Arrow.Code<U>,
      Bank.realized_meaning(ast,rf,attachments,U,authored),sym,b,Bank.descend(ast,rf,U,s)):
  match dec:
    case (bv,mem):
      correspondence_of_pre(ast,rf,hnodup,attachments,U,authored,authored_ext,s,selected,
        typeds,adms,bch,bdt1,bdt2,bcts,locs,hc,ha,hg,sym,b,
        Bank.glued_declarations_to(ast,rf,hnodup,attachments,sym,b,mem))

# [proof->req~clafer-compile-realization~1]
def correspondence_of(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
        Vertex.Code<U>,Arrow.Code<U>> -> Type,
    authored_ext: Diagram.Extensional(CompileInput.ConstraintId<ast>,
      Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
      Vertex.Code<U>,Arrow.Code<U>,authored),
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    selected: InhCore.Selected(EffCore.entry_count(ast),InhCore.of_ast(ast,rf)),
    typeds: Structural.Copies(3n,Structural.Typed(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s)),
    adms: Structural.Copies(13n,Structural.Admitted(EffCore.entry_count(ast),U,s)),
    bch: Interpret.BatchContainsHeads(EffCore.entry_count(ast),U,s),
    bdt1: Interpret.BatchDerefTargets(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s),
    bdt2: Interpret.BatchDerefTargets(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s),
    bcts: @+d: Occurrence.At(ast) ->
      GroupSemantics.BatchChildTyped(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d),
    locs: Structural.Copies(4n,Bridge.LocalConditions(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s)),
    hc: AuthoredHolds(ast,rf,hnodup,attachments,U,authored,s),
    ha: InhCore.Abstracts(EffCore.entry_count(ast),U,InhCore.of_ast(ast,rf),s),
    hg: InhCore.Groups(EffCore.entry_count(ast),U,InhCore.of_ast(ast,rf),s)) ->
    GluedRealizedIsModel(ast,rf,hnodup,attachments,U,authored,Bank.descend(ast,rf,U,s)):
  sym => b => dec =>
    correspondence_of_step(ast,rf,hnodup,attachments,U,authored,authored_ext,s,selected,
      typeds,adms,bch,bdt1,bdt2,bcts,locs,hc,ha,hg,sym,b,dec)

# Whole-model equivalence (Clafer.Compile.Realization.whole_model).
def whole_model_to_pack(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
        Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    ht: Structural.Typed(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s),
    hr: Structural.Rooted(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s),
    hd: Structural.DeclarationDisjoint(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s),
    corr: Bridge.LocalConditions(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s) &
      (AuthoredHolds(ast,rf,hnodup,attachments,U,authored,s) &
       (InhCore.Abstracts(EffCore.entry_count(ast),U,InhCore.of_ast(ast,rf),s) &
        InhCore.Groups(EffCore.entry_count(ast),U,InhCore.of_ast(ast,rf),s)))) ->
    (InhCore.Satisfies<EffCore.entry_count(ast),U,InhCore.of_ast(ast,rf),s> &
     AuthoredHolds(ast,rf,hnodup,attachments,U,authored,s)):
  match corr:
    case (hl,(hc,(ha,hg))):
      (InhCore.Satisfies{ht,hr,hl,ha,hg,hd},hc)

# [proof->req~clafer-compile-realization~1]
def whole_model_to(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
        Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    selected: InhCore.Selected(EffCore.entry_count(ast),InhCore.of_ast(ast,rf)),
    typeds_main: Structural.Copies(5n,Structural.Typed(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s)),
    typeds_p: Structural.Copies(12n,Structural.Typed(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s)),
    typeds_r: Structural.Copies(12n,Structural.Typed(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s)),
    adms: Structural.Copies(8n,Structural.Admitted(EffCore.entry_count(ast),U,s)),
    bch: Interpret.BatchContainsHeads(EffCore.entry_count(ast),U,s),
    bcts: @+d: Occurrence.At(ast) ->
      GroupSemantics.BatchChildTyped(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d),
    certs_disj: @+p: Bank.ExplicitId<ast,rf> ->
      Fan.DisjointCert<U,Fan.ast_member_count(ast,rf,Bank.explicit_val(ast,rf,p)),
        Graph.compose(
          Arity.Fan<Index.At(Fan.ast_member_count(ast,rf,Bank.explicit_val(ast,rf,p)))>,
          Index.At(Fan.ast_member_count(ast,rf,Bank.explicit_val(ast,rf,p))),
          Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          Vertex.Code<U>,Arrow.Code<U>,
          Fan.ast_fan_binding(ast,rf,Bank.explicit_val(ast,rf,p)),
          Bridge.interpret_ast_code(ast,rf,U,s))>,
    certs_fld: @+p: Bank.FieldId<ast,rf> ->
      FieldCert<ast,rf,U,p,GroupSemantics.ast_group_diagram(ast,rf,U,s,Bank.field_val(ast,rf,p))>,
    certs_grp: @+gid: Groups.GroupId(ast,rf) ->
      GroupSemantics.Certificate<Occurrence.At(ast),U,CompileFamily.family_code(ast,rf),gid,
        GroupSemantics.ast_group_diagram(ast,rf,U,s,
          GroupSupport.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,rf),gid))>,
    hms_main: Structural.Copies(5n,GluedRealizedIsModel(ast,rf,hnodup,attachments,U,authored,Bank.descend(ast,rf,U,s))),
    hms_p: Structural.Copies(6n,GluedRealizedIsModel(ast,rf,hnodup,attachments,U,authored,Bank.descend(ast,rf,U,s))),
    hms_r: Structural.Copies(6n,GluedRealizedIsModel(ast,rf,hnodup,attachments,U,authored,Bank.descend(ast,rf,U,s))),
    hm_inh: GluedRealizedIsModel(ast,rf,hnodup,attachments,U,authored,Bank.descend(ast,rf,U,s)),
    hm_auth: GluedRealizedIsModel(ast,rf,hnodup,attachments,U,authored,Bank.descend(ast,rf,U,s)),
    lhs: Structural.Typed(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s) &
      (Structural.Rooted(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s) &
       (Structural.DeclarationDisjoint(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s) &
        GluedRealizedIsModel(ast,rf,hnodup,attachments,U,authored,Bank.descend(ast,rf,U,s))))) ->
    (InhCore.Satisfies<EffCore.entry_count(ast),U,InhCore.of_ast(ast,rf),s> &
     AuthoredHolds(ast,rf,hnodup,attachments,U,authored,s)):
  match lhs:
    case (ht,(hr,(hd,hm_cov))):
      whole_model_to_pack(ast,rf,hnodup,attachments,U,authored,s,ht,hr,hd,
        correspondence_to(ast,rf,hnodup,attachments,U,authored,s,selected,
          typeds_main,typeds_p,typeds_r,adms,bch,bcts,
          certs_disj,certs_fld,certs_grp,
          hms_main,hms_p,hms_r,hm_inh,hm_auth,hm_cov))

# [proof->req~clafer-compile-realization~1]
def whole_model_of(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
        Vertex.Code<U>,Arrow.Code<U>> -> Type,
    authored_ext: Diagram.Extensional(CompileInput.ConstraintId<ast>,
      Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
      Vertex.Code<U>,Arrow.Code<U>,authored),
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    selected: InhCore.Selected(EffCore.entry_count(ast),InhCore.of_ast(ast,rf)),
    typeds: Structural.Copies(3n,Structural.Typed(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s)),
    adms: Structural.Copies(13n,Structural.Admitted(EffCore.entry_count(ast),U,s)),
    bch: Interpret.BatchContainsHeads(EffCore.entry_count(ast),U,s),
    bdt1: Interpret.BatchDerefTargets(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s),
    bdt2: Interpret.BatchDerefTargets(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s),
    bcts: @+d: Occurrence.At(ast) ->
      GroupSemantics.BatchChildTyped(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d),
    locs_extra: Structural.Copies(3n,Bridge.LocalConditions(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s)),
    rhs: InhCore.Satisfies<EffCore.entry_count(ast),U,InhCore.of_ast(ast,rf),s> &
      AuthoredHolds(ast,rf,hnodup,attachments,U,authored,s)) ->
    (Structural.Typed(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s) &
     (Structural.Rooted(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s) &
      (Structural.DeclarationDisjoint(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s) &
       GluedRealizedIsModel(ast,rf,hnodup,attachments,U,authored,Bank.descend(ast,rf,U,s))))):
  match rhs:
    case (InhCore.Satisfies{ht,hr,hl0,ha,hg,hd},hc):
      (ht,
       (hr,
        (hd,
         correspondence_of(ast,rf,hnodup,attachments,U,authored,authored_ext,s,selected,
           typeds,adms,bch,bdt1,bdt2,bcts,(hl0,locs_extra),hc,ha,hg))))
