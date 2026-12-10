import Base
import ./Core.bend as Core
import ../structural_semantics/Core.bend as EffCore
import ../structural_semantics/Structural.bend as Structural
import ../structural_semantics/Interpret.bend as Interpret
import ../structural_semantics/Bridge.bend as Bridge
import ../syntax/Data.bend as Syntax
import ../shape/Roles.bend as ShapeRoles
import ../shape/Slots.bend as Slots
import ../mcs_family/Reference.bend as FamilyRef
import ../mcs_family/Family.bend as Family
import ../mcs_family/Shared.bend as Shared
import ../mcs_family/Occurrence.bend as FamOcc
import ../compile_local/Id.bend as LocalId
import ../compile_local/Bank.bend as LocalBank
import ../../FormalCD/structure/Arrow.bend as SchemaArrow
import ../../FormalCD/vocabulary/Builtins.bend as Builtins
import ../../FormalCD/disciplines/FormulaSatisfaction.bend as FormulaSatisfaction
import ../../FormalCD/canonical_reflection/KeyReflection.bend as KeyReflection
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# SoSyM §6.2.4–5 and Appendix 5 (Clafer.Semantics.RealizationLocal):
# Local-bank correspondence beyond the guarded leaf-super fragment.
# Only Core.Selected (parentless basic super targets and parented references)
# is required here; abstract bodies are permitted.

# Selected projections for inclusion elimination and parented-reference keys.
def selected_super_parent_none(+n: Nat, +m: Core.Core<n>,
    selected: Core.Selected(n,m),
    +c: Index.At(n), +e: Index.At(n),
    +hsup: {EffCore.row_super(n,Core.eff(n,m),c) == Some{e} : Maybe<&2,Index.At(n)>}) ->
    {EffCore.row_parent(n,Core.eff(n,m),e) == None{} : Maybe<&2,Index.At(n)>}:
  match selected:
    case (exp_ok,(par_none_exp,(sup_ok,(tgt_ok,rank_ok)))):
      Bridge.data_pair_snd(
        {EffCore.row_abstract(n,Core.eff(n,m),e) == True{} : Bool},
        {EffCore.row_parent(n,Core.eff(n,m),e) == None{} : Maybe<&2,Index.At(n)>},
        exp_ok(e,
          Bridge.data_pair_fst(
            {Core.explicit_abstract_at(n,m,e) == True{} : Bool},
            {EffCore.row_ref(n,Core.eff(n,m),e) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(n)>},
            sup_ok(c,e,hsup))))

def selected_super_ref_basic(+n: Nat, +m: Core.Core<n>,
    selected: Core.Selected(n,m),
    +c: Index.At(n), +e: Index.At(n),
    +hsup: {EffCore.row_super(n,Core.eff(n,m),c) == Some{e} : Maybe<&2,Index.At(n)>}) ->
    {EffCore.row_ref(n,Core.eff(n,m),e) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(n)>}:
  match selected:
    case (exp_ok,(par_none_exp,(sup_ok,(tgt_ok,rank_ok)))):
      Bridge.data_pair_snd(
        {Core.explicit_abstract_at(n,m,e) == True{} : Bool},
        {EffCore.row_ref(n,Core.eff(n,m),e) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(n)>},
        sup_ok(c,e,hsup))

def selected_ref_has_parent(+n: Nat, +m: Core.Core<n>,
    selected: Core.Selected(n,m),
    +d: Index.At(n),
    +hr: {ShapeRoles.reference(FamilyRef.kind(Index.At(n),EffCore.row_ref(n,Core.eff(n,m),d))) == True{} : Bool}) ->
    {FamilyRef.present(Index.At(n),EffCore.row_parent(n,Core.eff(n,m),d)) == True{} : Bool}:
  match selected:
    case (exp_ok,(par_none_exp,(sup_ok,(tgt_ok,rank_ok)))):
      tgt_ok(d,
        Interpret.target_or_self(n,Core.eff(n,m),d),
        Bridge.target_present(n,Core.eff(n,m),d,hr))

# Inclusion dispatch under Selected (parentless basic super targets eliminate Source/Target roles).
def selected_inclusion_dispatch_some(+n: Nat, -U: Data, +m: Core.Core<n>,
    +s: Structural.Configuration<n,U>,
    selected: Core.Selected(n,m),
    adm_live: Structural.Admitted(n,U,s),
    adm_inj: Structural.Admitted(n,U,s),
    inherits: Structural.Inherits(n,U,Core.eff(n,m),s),
    +c: Index.At(n), +e: Index.At(n),
    +hsup: {EffCore.row_super(n,Core.eff(n,m),c) == Some{e} : Maybe<&2,Index.At(n)>},
    +role: Shared.Class<
      Slots.Enabled(FamilyRef.present(Index.At(n),EffCore.row_parent(n,Core.eff(n,m),c))),
      Slots.Enabled(FamilyRef.present(Index.At(n),EffCore.row_parent(n,Core.eff(n,m),e))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),EffCore.row_ref(n,Core.eff(n,m),c)))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),EffCore.row_ref(n,Core.eff(n,m),e))))>) ->
    Dispatch.inclusion(U,
      Packet.Unary{
        Structural.head_at(n,U,s,Interpret.incl_src_decl(n,Core.eff(n,m),c,Some{e},role)),
        Structural.head_at(n,U,s,Interpret.incl_dst_decl(n,Core.eff(n,m),c,Some{e},role)),
        Interpret.inclusion_edge(U,
          Structural.head_at(n,U,s,Interpret.incl_src_decl(n,Core.eff(n,m),c,Some{e},role)),
          Structural.head_at(n,U,s,Interpret.incl_dst_decl(n,Core.eff(n,m),c,Some{e},role)))}):
  match role:
    case Shared.Head{}:
      Interpret.inclusion_of_inherits(n,U,Core.eff(n,m),s,c,e,hsup,inherits,adm_live,adm_inj)
    case Shared.Source{lp,rq}:
      Index.absurd(
        Dispatch.inclusion(U,
          Packet.Unary{
            Structural.head_at(n,U,s,Interpret.incl_src_decl(n,Core.eff(n,m),c,Some{e},Shared.Source{lp,rq})),
            Structural.head_at(n,U,s,Interpret.incl_dst_decl(n,Core.eff(n,m),c,Some{e},Shared.Source{lp,rq})),
            Interpret.inclusion_edge(U,
              Structural.head_at(n,U,s,Interpret.incl_src_decl(n,Core.eff(n,m),c,Some{e},Shared.Source{lp,rq})),
              Structural.head_at(n,U,s,Interpret.incl_dst_decl(n,Core.eff(n,m),c,Some{e},Shared.Source{lp,rq})))}),
        LocalId.disabled_slot(
          FamilyRef.present(Index.At(n),EffCore.row_parent(n,Core.eff(n,m),e)),
          Equal.cong(Maybe<&2,Index.At(n)>,Bool,FamilyRef.present(Index.At(n)),
            EffCore.row_parent(n,Core.eff(n,m),e),None{},
            selected_super_parent_none(n,m,selected,c,e,hsup)),
          rq))
    case Shared.Target{lr,rs}:
      Index.absurd(
        Dispatch.inclusion(U,
          Packet.Unary{
            Structural.head_at(n,U,s,Interpret.incl_src_decl(n,Core.eff(n,m),c,Some{e},Shared.Target{lr,rs})),
            Structural.head_at(n,U,s,Interpret.incl_dst_decl(n,Core.eff(n,m),c,Some{e},Shared.Target{lr,rs})),
            Interpret.inclusion_edge(U,
              Structural.head_at(n,U,s,Interpret.incl_src_decl(n,Core.eff(n,m),c,Some{e},Shared.Target{lr,rs})),
              Structural.head_at(n,U,s,Interpret.incl_dst_decl(n,Core.eff(n,m),c,Some{e},Shared.Target{lr,rs})))}),
        LocalId.disabled_slot(
          ShapeRoles.reference(FamilyRef.kind(Index.At(n),EffCore.row_ref(n,Core.eff(n,m),e))),
          Equal.cong(FamilyRef.Reference<Index.At(n)>,Bool,
            z => ShapeRoles.reference(FamilyRef.kind(Index.At(n),z)),
            EffCore.row_ref(n,Core.eff(n,m),e),FamilyRef.Basic{},
            selected_super_ref_basic(n,m,selected,c,e,hsup)),
          rs))

def selected_inclusion_dispatch_opt(+n: Nat, -U: Data, +m: Core.Core<n>,
    +s: Structural.Configuration<n,U>,
    selected: Core.Selected(n,m),
    adm_live: Structural.Admitted(n,U,s),
    adm_inj: Structural.Admitted(n,U,s),
    inherits: Structural.Inherits(n,U,Core.eff(n,m),s),
    +c: Index.At(n), +opt: Maybe<&2,Index.At(n)>,
    +hopt: {EffCore.row_super(n,Core.eff(n,m),c) == opt : Maybe<&2,Index.At(n)>},
    +slot: FamOcc.Selected(Index.At(n),EffCore.row_fn(n,Core.eff(n,m)),c,opt)) ->
    Dispatch.inclusion(U,
      Packet.Unary{
        Structural.head_at(n,U,s,Interpret.incl_src_decl(n,Core.eff(n,m),c,opt,slot)),
        Structural.head_at(n,U,s,Interpret.incl_dst_decl(n,Core.eff(n,m),c,opt,slot)),
        Interpret.inclusion_edge(U,
          Structural.head_at(n,U,s,Interpret.incl_src_decl(n,Core.eff(n,m),c,opt,slot)),
          Structural.head_at(n,U,s,Interpret.incl_dst_decl(n,Core.eff(n,m),c,opt,slot)))}):
  match opt:
    case None{}:
      Index.absurd(
        Dispatch.inclusion(U,
          Packet.Unary{
            Structural.head_at(n,U,s,Interpret.incl_src_decl(n,Core.eff(n,m),c,None{},slot)),
            Structural.head_at(n,U,s,Interpret.incl_dst_decl(n,Core.eff(n,m),c,None{},slot)),
            Interpret.inclusion_edge(U,
              Structural.head_at(n,U,s,Interpret.incl_src_decl(n,Core.eff(n,m),c,None{},slot)),
              Structural.head_at(n,U,s,Interpret.incl_dst_decl(n,Core.eff(n,m),c,None{},slot)))}),
        slot)
    case Some{e}:
      selected_inclusion_dispatch_some(n,U,m,s,selected,adm_live,adm_inj,inherits,c,e,hopt,slot)

def selected_inclusion_dispatch(+n: Nat, -U: Data, +m: Core.Core<n>,
    +s: Structural.Configuration<n,U>,
    selected: Core.Selected(n,m),
    adm_live: Structural.Admitted(n,U,s),
    adm_inj: Structural.Admitted(n,U,s),
    inherits: Structural.Inherits(n,U,Core.eff(n,m),s),
    +c: Index.At(n),
    +sbox: FamOcc.SelectedBox<Index.At(n),EffCore.row_fn(n,Core.eff(n,m)),c>) ->
    Dispatch.inclusion(U,Interpret.inclusion_packet(n,U,Core.eff(n,m),s,c,sbox)):
  match sbox:
    case FamOcc.SelectedBox{slot}:
      selected_inclusion_dispatch_opt(n,U,m,s,selected,adm_live,adm_inj,inherits,c,
        EffCore.row_super(n,Core.eff(n,m),c),{==},slot)

# Forward satisfaction of each LocalId on interpret_code under Selected.
def local_model_at(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    selected: Core.Selected(n,m),
    typeds: Structural.Copies(3n,Structural.Typed(n,U,Core.eff(n,m),s)),
    adms: Structural.Copies(13n,Structural.Admitted(n,U,s)),
    loc1: Bridge.LocalConditions(n,U,Core.eff(n,m),s),
    loc2: Bridge.LocalConditions(n,U,Core.eff(n,m),s),
    loc3: Bridge.LocalConditions(n,U,Core.eff(n,m),s),
    loc4: Bridge.LocalConditions(n,U,Core.eff(n,m),s),
    bch: Interpret.BatchContainsHeads(n,U,s),
    bdt1: Interpret.BatchDerefTargets(n,U,Core.eff(n,m),s),
    bdt2: Interpret.BatchDerefTargets(n,U,Core.eff(n,m),s),
    +id: LocalId.LocalId<Index.At(n),EffCore.core_family(n,Core.eff(n,m))>) ->
    FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
      Index.At(n),FamOcc.MapId<Index.At(n),EffCore.core_family(n,Core.eff(n,m))>,
      Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),
      Interpret.interpret_code(n,U,Core.eff(n,m),s),Bridge.local_formula(n,Core.eff(n,m),id)):
  match typeds:
    case (t1,(t2,(t3,tr))):
      match adms:
        case (a1,(a2,(a3,(a4,(a5,(a6,(a7,(a8,(a9,(a10,(a11,(a12,(a13,ar))))))))))))):
          match loc1:
            case (inh1,(par1,(ref1,(key1,mul1)))):
              match loc2:
                case (inh2,(par2,(ref2,(key2,mul2)))):
                  match loc3:
                    case (inh3,(par3,(ref3,(key3,mul3)))):
                      match loc4:
                        case (inh4,(par4,(ref4,(key4,mul4)))):
                          match id:
                            case LocalId.SetValued{d,map,ordinary}:
                              +e: EffCore.Core<n> = Core.eff(n,m)
                              Concrete.respects(U)(Builtin.SetValued{},
                                Packet.unary_code(U,Bridge.ordinary_packet(n,U,e,s,d,map)),
                                Graph.compose(Arity.Unary,Unit,Index.At(n),FamOcc.MapId<Index.At(n),EffCore.core_family(n,e)>,
                                  Vertex.Code<U>,Arrow.Code<U>,
                                  SchemaArrow.set_valued(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,
                                    Index.At(n),FamOcc.MapId<Index.At(n),EffCore.core_family(n,e)>,Builtins.code(),
                                    LocalBank.role_graph(Index.At(n),EffCore.core_root(n,e),EffCore.row_fn(n,e)),
                                    FamOcc.Ordinary{d,map}),
                                  Interpret.interpret_code(n,U,e,s)),
                                Bridge.ordinary_set_binding_same(n,U,e,s,d,map),
                                Concrete.introduce(U,Builtin.SetValued{},Bridge.ordinary_packet(n,U,e,s,d,map),
                                  Bridge.ordinary_packet_admitted(n,U,e,s,d,map,a1,a2,a3,a4),
                                  Bridge.local_model_set_valued(n,U,e,s,a5,key1,d,map,ordinary)))
                            case LocalId.Multiplicity{d,map}:
                              +e: EffCore.Core<n> = Core.eff(n,m)
                              +rng: Builtin.Range = LocalBank.map_range(Index.At(n),EffCore.row_fn(n,e),d,map)
                              Concrete.respects(U)(Builtin.TargetMultiplicity{rng},
                                Packet.unary_code(U,Bridge.ordinary_packet(n,U,e,s,d,map)),
                                Graph.compose(Arity.Unary,Unit,Index.At(n),FamOcc.MapId<Index.At(n),EffCore.core_family(n,e)>,
                                  Vertex.Code<U>,Arrow.Code<U>,
                                  SchemaArrow.binding(Index.At(n),FamOcc.MapId<Index.At(n),EffCore.core_family(n,e)>,
                                    LocalBank.role_graph(Index.At(n),EffCore.core_root(n,e),EffCore.row_fn(n,e)),
                                    FamOcc.Ordinary{d,map}),
                                  Interpret.interpret_code(n,U,e,s)),
                                Bridge.ordinary_mult_binding_same(n,U,e,s,d,map),
                                Concrete.introduce(U,Builtin.TargetMultiplicity{rng},Bridge.ordinary_packet(n,U,e,s,d,map),
                                  Bridge.ordinary_packet_admitted(n,U,e,s,d,map,a1,a2,a3,a4),
                                  Bridge.local_model_multiplicity(n,U,e,s,t1,t2,t3,
                                    (a5,(a6,(a7,(a8,(a9,(a10,(a11,(a12,(a13,Unit{}))))))))),
                                    par1,ref1,ref2,ref3,ref4,mul1,bch,bdt1,bdt2,d,map)))
                            case LocalId.Inclusion{c,FamOcc.SelectedBox{slot}}:
                              +e: EffCore.Core<n> = Core.eff(n,m)
                              +src_d: Index.At(n) = Interpret.incl_src_decl(n,e,c,EffCore.row_super(n,e,c),slot)
                              +dst_d: Index.At(n) = Interpret.incl_dst_decl(n,e,c,EffCore.row_super(n,e,c),slot)
                              Concrete.respects(U)(Builtin.Inclusion{},
                                Packet.unary_code(U,Interpret.inclusion_packet(n,U,e,s,c,FamOcc.SelectedBox{slot})),
                                Graph.compose(Arity.Unary,Unit,Index.At(n),FamOcc.MapId<Index.At(n),EffCore.core_family(n,e)>,
                                  Vertex.Code<U>,Arrow.Code<U>,
                                  SchemaArrow.inclusion(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,
                                    Index.At(n),FamOcc.MapId<Index.At(n),EffCore.core_family(n,e)>,Builtins.code(),
                                    LocalBank.role_graph(Index.At(n),EffCore.core_root(n,e),EffCore.row_fn(n,e)),
                                    FamOcc.Inclusion{c,FamOcc.SelectedBox{slot}}),
                                  Interpret.interpret_code(n,U,e,s)),
                                Bridge.inclusion_binding_same(n,U,e,s,c,FamOcc.SelectedBox{slot}),
                                Concrete.introduce(U,Builtin.Inclusion{},
                                  Interpret.inclusion_packet(n,U,e,s,c,FamOcc.SelectedBox{slot}),
                                  Bridge.unary_packet_admitted(U,
                                    Structural.head_at(n,U,s,src_d),
                                    Structural.head_at(n,U,s,dst_d),
                                    Interpret.inclusion_edge(U,Structural.head_at(n,U,s,src_d),Structural.head_at(n,U,s,dst_d)),
                                    a1(src_d),a2(dst_d),
                                    Interpret.inclusion_arrow_valid(n,U,e,s,c,FamOcc.SelectedBox{slot},a3,a4)),
                                  selected_inclusion_dispatch(n,U,m,s,selected,a5,a6,inh1,c,FamOcc.SelectedBox{slot})))
                            case LocalId.Inverse{d,hp}:
                              +e: EffCore.Core<n> = Core.eff(n,m)
                              +pos: Index.At(n) = Interpret.parent_or_self(n,e,d)
                              Concrete.respects(U)(Builtin.Inverse{},
                                Packet.opposite_code(U,Interpret.inverse_packet(n,U,e,s,d)),
                                Graph.compose(Arity.Opposite,Bool,Index.At(n),FamOcc.MapId<Index.At(n),EffCore.core_family(n,e)>,
                                  Vertex.Code<U>,Arrow.Code<U>,
                                  Graph.compose(Arity.Opposite,Bool,
                                    Family.ClassBox<Index.At(n),EffCore.row_fn(n,e),d>,
                                    Family.MapBox<Index.At(n),EffCore.row_fn(n,e),d>,
                                    Index.At(n),FamOcc.MapId<Index.At(n),EffCore.core_family(n,e)>,
                                    LocalBank.inverse_local(Index.At(n),EffCore.row_fn(n,e),d,hp),
                                    LocalBank.role_binding(Index.At(n),EffCore.core_root(n,e),EffCore.row_fn(n,e),d)),
                                  Interpret.interpret_code(n,U,e,s)),
                                Bridge.inverse_binding_same(n,U,e,s,d,hp),
                                Concrete.introduce(U,Builtin.Inverse{},Interpret.inverse_packet(n,U,e,s,d),
                                  Bridge.opposite_packet_admitted(U,
                                    Structural.head_at(n,U,s,pos),Structural.head_at(n,U,s,d),
                                    Interpret.head_edge(n,U,e,s,d),Interpret.parent_edge(n,U,e,s,d),
                                    a1(pos),a2(d),
                                    Interpret.head_arrow_valid(n,U,e,s,d,a3(pos),a4(d)),
                                    Interpret.parent_arrow_valid(n,U,e,s,d,a5(d),a6(pos))),
                                  Interpret.parent_inverse(n,U,e,s,d)))
                            case LocalId.Commutation{d,hp,hr}:
                              +e: EffCore.Core<n> = Core.eff(n,m)
                              +pos: Index.At(n) = Interpret.parent_or_self(n,e,d)
                              +tos: Index.At(n) = Interpret.target_or_self(n,e,d)
                              Concrete.respects(U)(Builtin.Commutation{},
                                Packet.triangle_code(U,Interpret.triangle_packet(n,U,e,s,d)),
                                Graph.compose(Arity.Triangle,Arity.TriangleEdge,Index.At(n),FamOcc.MapId<Index.At(n),EffCore.core_family(n,e)>,
                                  Vertex.Code<U>,Arrow.Code<U>,
                                  Graph.compose(Arity.Triangle,Arity.TriangleEdge,
                                    Family.ClassBox<Index.At(n),EffCore.row_fn(n,e),d>,
                                    Family.MapBox<Index.At(n),EffCore.row_fn(n,e),d>,
                                    Index.At(n),FamOcc.MapId<Index.At(n),EffCore.core_family(n,e)>,
                                    LocalBank.triangle_local(Index.At(n),EffCore.row_fn(n,e),d,hp,hr),
                                    LocalBank.role_binding(Index.At(n),EffCore.core_root(n,e),EffCore.row_fn(n,e),d)),
                                  Interpret.interpret_code(n,U,e,s)),
                                Bridge.triangle_binding_same(n,U,e,s,d,hp,hr),
                                Concrete.introduce(U,Builtin.Commutation{},Interpret.triangle_packet(n,U,e,s,d),
                                  Bridge.triangle_packet_admitted(U,
                                    Structural.head_at(n,U,s,pos),
                                    Structural.head_at(n,U,s,d),
                                    Structural.head_at(n,U,s,tos),
                                    Interpret.head_edge(n,U,e,s,d),
                                    Interpret.deref_edge(n,U,e,s,d),
                                    Interpret.target_edge(n,U,e,s,d),
                                    a1(pos),a2(d),a3(tos),
                                    Interpret.head_arrow_valid(n,U,e,s,d,a4(pos),a5(d)),
                                    Interpret.deref_arrow_valid(n,U,e,s,d,a6(d),a7(tos)),
                                    Interpret.target_arrow_valid(n,U,e,s,d,a8(pos),a9(tos))),
                                  Interpret.target_commutes(n,U,e,s,d)))
                            case LocalId.LiteralKey{d,hk,hp}:
                              +e: EffCore.Core<n> = Core.eff(n,m)
                              +pos: Index.At(n) = Interpret.parent_or_self(n,e,d)
                              +tos: Index.At(n) = Interpret.target_or_self(n,e,d)
                              +hp_some: {EffCore.row_parent(n,e,d) == Some{pos} : Maybe<&2,Index.At(n)>} =
                                Bridge.parent_present(n,e,d,hp)
                              +ht_some: {EffCore.row_target(n,e,d) == Some{tos} : Maybe<&2,Index.At(n)>} =
                                Bridge.target_present(n,e,d,Bridge.set_kind_is_reference(FamilyRef.kind(Index.At(n),EffCore.row_ref(n,e,d)),hk))
                              Concrete.respects(U)(Builtin.KeyFamily{2n},
                                Packet.fan_out_code(U,2n,Interpret.key_packet(n,U,e,s,d)),
                                Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Index.At(n),FamOcc.MapId<Index.At(n),EffCore.core_family(n,e)>,
                                  Vertex.Code<U>,Arrow.Code<U>,
                                  Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),
                                    Family.ClassBox<Index.At(n),EffCore.row_fn(n,e),d>,
                                    Family.MapBox<Index.At(n),EffCore.row_fn(n,e),d>,
                                    Index.At(n),FamOcc.MapId<Index.At(n),EffCore.core_family(n,e)>,
                                    LocalBank.key_local(Index.At(n),EffCore.row_fn(n,e),d,hk,hp),
                                    LocalBank.role_binding(Index.At(n),EffCore.core_root(n,e),EffCore.row_fn(n,e),d)),
                                  Interpret.interpret_code(n,U,e,s)),
                                Bridge.key_binding_same(n,U,e,s,d,hk,hp),
                                Concrete.introduce(U,Builtin.KeyFamily{2n},Interpret.key_packet(n,U,e,s,d),
                                  Bridge.key_packet_admitted(n,U,e,s,d,a1,a2,a3),
                                  Interpret.key_local_of_keys(n,U,e,s,t1,(a4,(a5,(a6,(a7,(a8,Unit{}))))),
                                    par1,ref1,key1,d,pos,tos,hk,hp_some,ht_some)))

# [proof->req~clafer-inherited-realization~1]
def local_model(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    selected: Core.Selected(n,m),
    typeds: Structural.Copies(3n,Structural.Typed(n,U,Core.eff(n,m),s)),
    adms: Structural.Copies(13n,Structural.Admitted(n,U,s)),
    locs: Structural.Copies(4n,Bridge.LocalConditions(n,U,Core.eff(n,m),s)),
    bch: Interpret.BatchContainsHeads(n,U,s),
    bdt1: Interpret.BatchDerefTargets(n,U,Core.eff(n,m),s),
    bdt2: Interpret.BatchDerefTargets(n,U,Core.eff(n,m),s)) ->
    Bridge.LocalIsModel(n,U,Core.eff(n,m),Interpret.interpret_code(n,U,Core.eff(n,m),s)):
  match locs:
    case (l1,(l2,(l3,(l4,lr)))):
      Bridge.local_is_model_of_ids(n,U,Core.eff(n,m),Interpret.interpret_code(n,U,Core.eff(n,m),s),
        id => local_model_at(n,U,m,s,selected,typeds,adms,l1,l2,l3,l4,bch,bdt1,bdt2,id))

# Backward reflection from LocalIsModel on interpret_code to LocalConditions under Selected.
def with_bool_true(+b: Bool, hb: {b == True{} : Bool}, -R: Type,
    k: @+h: {b == True{} : Bool} -> R) -> R:
  match b:
    case True{}: k({==})
    case False{}: Index.absurd(R,Logic.false_true(hb))

def backward_keys_with_parent(+n: Nat, -U: Data, +e: EffCore.Core<n>,
    +s: Structural.Configuration<n,U>,
    typed: Structural.Typed(n,U,e,s),
    ps: Structural.Copies(6n,Structural.Parents(n,U,e,s)),
    rs: Structural.Copies(6n,Structural.References(n,U,e,s)),
    adms: Structural.Copies(6n,Structural.Admitted(n,U,s)),
    model: Bridge.LocalIsModel(n,U,e,Interpret.interpret_code(n,U,e,s)),
    +d: Index.At(n),
    +hk: {FamilyRef.kind(Index.At(n),EffCore.row_ref(n,e,d)) == Syntax.ReferenceSet{} : Syntax.DeclKind},
    +href: {ShapeRoles.reference(FamilyRef.kind(Index.At(n),EffCore.row_ref(n,e,d))) == True{} : Bool},
    +hpres: {FamilyRef.present(Index.At(n),EffCore.row_parent(n,e,d)) == True{} : Bool},
    +xu: U, +yu: U,
    ant: Structural.KeyAntecedent(n,U,s,d,xu,yu)) -> {xu == yu : U}:
  +pos: Index.At(n) = Interpret.parent_or_self(n,e,d)
  +tos: Index.At(n) = Interpret.target_or_self(n,e,d)
  +hp_some: {EffCore.row_parent(n,e,d) == Some{pos} : Maybe<&2,Index.At(n)>} =
    Bridge.parent_present(n,e,d,hpres)
  +ht_some: {EffCore.row_target(n,e,d) == Some{tos} : Maybe<&2,Index.At(n)>} =
    Bridge.target_present(n,e,d,href)
  Interpret.key_local_to_keys(n,U,e,s,typed,ps,rs,adms,d,pos,tos,hp_some,ht_some,
    KeyReflection.reflect(U,2n,Interpret.key_packet(n,U,e,s,d),
      Concrete.respects(U)(Builtin.KeyFamily{2n},
        Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Index.At(n),FamOcc.MapId<Index.At(n),EffCore.core_family(n,e)>,
          Vertex.Code<U>,Arrow.Code<U>,
          Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),
            Family.ClassBox<Index.At(n),EffCore.row_fn(n,e),d>,
            Family.MapBox<Index.At(n),EffCore.row_fn(n,e),d>,
            Index.At(n),FamOcc.MapId<Index.At(n),EffCore.core_family(n,e)>,
            LocalBank.key_local(Index.At(n),EffCore.row_fn(n,e),d,hk,hpres),
            LocalBank.role_binding(Index.At(n),EffCore.core_root(n,e),EffCore.row_fn(n,e),d)),
          Interpret.interpret_code(n,U,e,s)),
        Packet.fan_out_code(U,2n,Interpret.key_packet(n,U,e,s,d)),
        Graph.sym(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<U>,Arrow.Code<U>,
          Packet.fan_out_code(U,2n,Interpret.key_packet(n,U,e,s,d)),
          Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Index.At(n),FamOcc.MapId<Index.At(n),EffCore.core_family(n,e)>,
            Vertex.Code<U>,Arrow.Code<U>,
            Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),
              Family.ClassBox<Index.At(n),EffCore.row_fn(n,e),d>,
              Family.MapBox<Index.At(n),EffCore.row_fn(n,e),d>,
              Index.At(n),FamOcc.MapId<Index.At(n),EffCore.core_family(n,e)>,
              LocalBank.key_local(Index.At(n),EffCore.row_fn(n,e),d,hk,hpres),
              LocalBank.role_binding(Index.At(n),EffCore.core_root(n,e),EffCore.row_fn(n,e),d)),
            Interpret.interpret_code(n,U,e,s)),
          Bridge.key_binding_same(n,U,e,s,d,hk,hpres)),
        Bridge.local_holds_at(n,U,e,Interpret.interpret_code(n,U,e,s),model,LocalId.LiteralKey{d,hk,hpres}))),
    xu,yu,ant)

def backward_keys(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    selected: Core.Selected(n,m),
    typed: Structural.Typed(n,U,Core.eff(n,m),s),
    ps: Structural.Copies(6n,Structural.Parents(n,U,Core.eff(n,m),s)),
    rs: Structural.Copies(6n,Structural.References(n,U,Core.eff(n,m),s)),
    adms: Structural.Copies(6n,Structural.Admitted(n,U,s)),
    model: Bridge.LocalIsModel(n,U,Core.eff(n,m),Interpret.interpret_code(n,U,Core.eff(n,m),s))) ->
    Structural.Keys(n,U,Core.eff(n,m),s):
  d => hk_in => xu => yu => ant =>
    +e: EffCore.Core<n> = Core.eff(n,m)
    +hk: {FamilyRef.kind(Index.At(n),EffCore.row_ref(n,e,d)) == Syntax.ReferenceSet{} : Syntax.DeclKind} = hk_in
    +href: {ShapeRoles.reference(FamilyRef.kind(Index.At(n),EffCore.row_ref(n,e,d))) == True{} : Bool} =
      Bridge.set_kind_is_reference(FamilyRef.kind(Index.At(n),EffCore.row_ref(n,e,d)),hk)
    with_bool_true(
      FamilyRef.present(Index.At(n),EffCore.row_parent(n,e,d)),
      selected_ref_has_parent(n,m,selected,d,href),
      {xu == yu : U},
      hpres => backward_keys_with_parent(n,U,e,s,typed,ps,rs,adms,model,d,hk,href,hpres,xu,yu,ant))

# [proof->req~clafer-inherited-realization~1]
def local_model_to(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    selected: Core.Selected(n,m),
    typeds_main: Structural.Copies(5n,Structural.Typed(n,U,Core.eff(n,m),s)),
    typeds_p: Structural.Copies(12n,Structural.Typed(n,U,Core.eff(n,m),s)),
    typeds_r: Structural.Copies(12n,Structural.Typed(n,U,Core.eff(n,m),s)),
    adms: Structural.Copies(8n,Structural.Admitted(n,U,s)),
    bch: Interpret.BatchContainsHeads(n,U,s),
    models_main: Structural.Copies(5n,Bridge.LocalIsModel(n,U,Core.eff(n,m),Interpret.interpret_code(n,U,Core.eff(n,m),s))),
    models_p: Structural.Copies(6n,Bridge.LocalIsModel(n,U,Core.eff(n,m),Interpret.interpret_code(n,U,Core.eff(n,m),s))),
    models_r: Structural.Copies(6n,Bridge.LocalIsModel(n,U,Core.eff(n,m),Interpret.interpret_code(n,U,Core.eff(n,m),s)))) ->
    Bridge.LocalConditions(n,U,Core.eff(n,m),s):
  match typeds_main:
    case (t1,(t2,(t3,(t4,(t5,tr))))):
      match adms:
        case (a1,(a2,adms6)):
          match models_main:
            case (m_inh,(m_par,(m_ref,(m_key,(m_mul,mr))))):
              +e: EffCore.Core<n> = Core.eff(n,m)
              (Bridge.backward_inherits(n,U,e,s,m_inh),
               (Bridge.backward_parents(n,U,e,s,t1,t2,m_par),
                (Bridge.backward_references(n,U,e,s,t3,t4,m_ref),
                 (backward_keys(n,U,m,s,selected,t5,
                    Bridge.build_parents_6(n,U,e,s,typeds_p,models_p),
                    Bridge.build_refs_6(n,U,e,s,typeds_r,models_r),
                    adms6,m_key),
                  Bridge.backward_multiplicities(n,U,e,s,a1,a2,bch,m_mul)))))
