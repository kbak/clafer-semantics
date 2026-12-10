import Base
import ./Core.bend as Core
import ./Structural.bend as Structural
import ./Interpret.bend as Interpret
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Lists.bend as Lists
import ../syntax/Defaults.bend as Defaults
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../shape/Recipe.bend as Recipe
import ../shape/Roles.bend as ShapeRoles
import ../shape/Slots.bend as Slots
import ../shape_diagram/Bindings.bend as ShapeBindings
import ../mcs_family/Reference.bend as FamilyRef
import ../mcs_family/Family.bend as Family
import ../mcs_family/Shared.bend as Shared
import ../mcs_family/Occurrence.bend as FamOcc
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/Canonical.bend as Canonical
import ../mcs_family/WellFormed.bend as FamWF
import ../mcs_formulas/Code.bend as BankCode
import ../mcs_formulas/Bank.bend as Bank
import ../mcs_formulas/LocalBinding.bend as LocalBinding
import ../compile_local/Id.bend as LocalId
import ../compile_local/Bank.bend as LocalBank
import ../compile_structure/Lookup.bend as Lookup
import ../compile_structure/Input.bend as CompileInput
import ../compile_structure/Family.bend as CompileFamily
import ../compile_basic/Compile.bend as Compile
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/structure/Arrow.bend as SchemaArrow
import ../../FormalCD/vocabulary/Builtins.bend as Builtins
import ../../FormalCD/vocabulary/Code.bend as Vocabulary
import ../../FormalCD/vocabulary/Embed.bend as Embed
import ../../FormalCD/vocabulary/Extension.bend as Extension
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../FormalCD/vocabulary/FormulaEquality.bend as FormulaEquality
import ../../FormalCD/vocabulary/Meaning.bend as VocabMeaning
import ../../FormalCD/disciplines/Envelope.bend as Envelope
import ../../FormalCD/disciplines/FormulaSatisfaction.bend as FormulaSatisfaction
import ../../FormalCD/canonical_builtins/Packet.bend as UnaryPacket
import ../../FormalCD/canonical_restrictions/Pair.bend as PairPacket
import ../../FormalCD/canonical_reflection/KeyCast.bend as KeyCast
import ../../FormalCD/canonical_reflection/KeyReflection.bend as KeyReflection
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Binding
import ../../DPGraph/admitted/Pair.bend as Pair
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/bagkeys/Members.bend as OutMembers
import ../../DPGraph/family/Family.bend as SpanFamily
import ../../DPGraph/inclusion/Ambient.bend as Ambient
import ../../DPGraph/inclusion/Inclusion.bend as LawInclusion
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../../DPGraph/isomorphism/Iso.bend as Iso
import ../../DPGraph/isomorphism/Unary.bend as IsoUnary
import ../../DPGraph/multiplicity/Batch.bend as Batch
import ../../DPGraph/multiplicity/BatchedIso.bend as BatchedIso
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/multiplicity/Meaning.bend as Multiplicity
import ../../DPGraph/multiplicity/Transport.bend as MultTransport
import ../../DPGraph/navigation/InclusionNormalization.bend as InclNorm
import ../../DPGraph/navigation/OneSpan.bend as OneSpan
import ../../DPGraph/pathpredicates/Composition.bend as Composition
import ../../DPGraph/pathpredicates/Inverse.bend as InvIso
import ../../DPGraph/pathpredicates/Meaning.bend as Path
import ../../DPGraph/predicates/Unary.bend as Unary
import ../../DPGraph/restriction/Model.bend as Model
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Semantics.bend as Semantics
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/support/Core.bend as Key

# SoSyM §6.2.4–5, B.1–B.5; Clafer.Semantics.Bridge, Clafer.Compile.EffectiveCore,
# and Clafer.Semantics.Normalization.

# ============================================================================
# Section 1: Local/Global Structural Split & Presence Helpers (Bridge.lean)
# ============================================================================

def opt_present_some(+n: Nat, +d: Index.At(n), +opt: Maybe<&2,Index.At(n)>,
    hp: {FamilyRef.present(Index.At(n),opt) == True{} : Bool}) ->
    {opt == Some{FamilyRef.get(Index.At(n),opt,d)} : Maybe<&2,Index.At(n)>}:
  match opt:
    case None{}:
      Index.absurd({None{} == Some{d} : Maybe<&2,Index.At(n)>},Logic.false_true(hp))
    case Some{p}: {==}

def parent_present(+n: Nat, +m: Core.Core<n>, +d: Index.At(n),
    hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool}) ->
    {Core.row_parent(n,m,d) == Some{Interpret.parent_or_self(n,m,d)} : Maybe<&2,Index.At(n)>}:
  opt_present_some(n,d,Core.row_parent(n,m,d),hp)

def ref_present_some(+n: Nat, +d: Index.At(n), +r: FamilyRef.Reference<Index.At(n)>,
    hr: {ShapeRoles.reference(FamilyRef.kind(Index.At(n),r)) == True{} : Bool}) ->
    {FamilyRef.target(Index.At(n),r) == Some{FamilyRef.get(Index.At(n),FamilyRef.target(Index.At(n),r),d)} : Maybe<&2,Index.At(n)>}:
  match r:
    case FamilyRef.Basic{}:
      Index.absurd({None{} == Some{d} : Maybe<&2,Index.At(n)>},Logic.false_true(hr))
    case FamilyRef.Set{t}: {==}
    case FamilyRef.Bag{t}: {==}

def target_present(+n: Nat, +m: Core.Core<n>, +d: Index.At(n),
    hr: {ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))) == True{} : Bool}) ->
    {Core.row_target(n,m,d) == Some{Interpret.target_or_self(n,m,d)} : Maybe<&2,Index.At(n)>}:
  ref_present_some(n,d,Core.row_ref(n,m,d),hr)

def parent_some_present(+n: Nat, +opt: Maybe<&2,Index.At(n)>, -p: Index.At(n),
    hp: {opt == Some{p} : Maybe<&2,Index.At(n)>}) ->
    {FamilyRef.present(Index.At(n),opt) == True{} : Bool}:
  Equal.cong(Maybe<&2,Index.At(n)>,Bool,FamilyRef.present(Index.At(n)),opt,Some{p},hp)

def ref_target_some_reference(+n: Nat, +r: FamilyRef.Reference<Index.At(n)>, -t: Index.At(n),
    ht: {FamilyRef.target(Index.At(n),r) == Some{t} : Maybe<&2,Index.At(n)>}) ->
    {ShapeRoles.reference(FamilyRef.kind(Index.At(n),r)) == True{} : Bool}:
  match r:
    case FamilyRef.Basic{}:
      Equal.cong(Maybe<&2,Index.At(n)>,Bool,FamilyRef.present(Index.At(n)),None{},Some{t},ht)
    case FamilyRef.Set{u}: {==}
    case FamilyRef.Bag{u}: {==}

def set_kind_is_reference(-k: Syntax.DeclKind,
    hk: {k == Syntax.ReferenceSet{} : Syntax.DeclKind}) ->
    {ShapeRoles.reference(k) == True{} : Bool}:
  Equal.cong(Syntax.DeclKind,Bool,ShapeRoles.reference,k,Syntax.ReferenceSet{},hk)

def set_kind_target_ordinary(-k: Syntax.DeclKind,
    hk: {k == Syntax.ReferenceSet{} : Syntax.DeclKind}) ->
    {LocalId.is_ordinary(ShapeRoles.mode(k,ShapeRoles.TargetArrow{})) == True{} : Bool}:
  Equal.cong(Syntax.DeclKind,Bool,
    z => LocalId.is_ordinary(ShapeRoles.mode(z,ShapeRoles.TargetArrow{})),
    k,Syntax.ReferenceSet{},hk)

def ordinary_ref_is_set(+k: Syntax.DeclKind,
    hr: {ShapeRoles.reference(k) == True{} : Bool},
    hord: {LocalId.is_ordinary(ShapeRoles.mode(k,ShapeRoles.TargetArrow{})) == True{} : Bool}) ->
    {k == Syntax.ReferenceSet{} : Syntax.DeclKind}:
  match k:
    case Syntax.Basic{}:
      Index.absurd({Syntax.Basic{} == Syntax.ReferenceSet{} : Syntax.DeclKind},Logic.false_true(hr))
    case Syntax.ReferenceSet{}: {==}
    case Syntax.ReferenceBag{}:
      Index.absurd({Syntax.ReferenceBag{} == Syntax.ReferenceSet{} : Syntax.DeclKind},Logic.false_true(hord))

def ref_has_parent_none_wf(+n: Nat, +m: Core.Core<n>,
    +wf: Core.WellFormed<n,m>, +sup: Core.Supported<n,m>,
    +d: Index.At(n),
    hp_none: {Core.row_parent(n,m,d) == None{} : Maybe<&2,Index.At(n)>},
    hr: {ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))) == True{} : Bool},
    +eq_root: Bool,
    heq_root: {Core.idx_eq(n,d,Core.core_root(n,m)) == eq_root : Bool}) -> Empty:
  match eq_root:
    case True{}:
      +r_basic_root: {Core.row_ref(n,m,Core.core_root(n,m)) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(n)>} =
        Core.wf_root_ref_basic(n,m,wf)
      +hd_root: {d == Core.core_root(n,m) : Index.At(n)} =
        Core.idx_eq_sound(n,d,Core.core_root(n,m),heq_root)
      +r_basic_d: {Core.row_ref(n,m,d) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(n)>} =
        Equal.trans(FamilyRef.Reference<Index.At(n)>,
          Core.row_ref(n,m,d),Core.row_ref(n,m,Core.core_root(n,m)),FamilyRef.Basic{},
          Equal.cong(Index.At(n),FamilyRef.Reference<Index.At(n)>,x => Core.row_ref(n,m,x),d,Core.core_root(n,m),hd_root),
          r_basic_root)
      Logic.false_true(Equal.trans(Bool,False{},
        ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),True{},
        Equal.sym(Bool,ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),False{},
          Equal.cong(FamilyRef.Reference<Index.At(n)>,Bool,
            z => ShapeRoles.reference(FamilyRef.kind(Index.At(n),z)),
            Core.row_ref(n,m,d),FamilyRef.Basic{},r_basic_d)),
        hr))
    case False{}:
      +habs: {Core.row_abstract(n,m,d) == True{} : Bool} =
        Core.wf_parentless_abstract(n,m,wf,d,hp_none,heq =>
          Logic.false_true(Equal.trans(Bool,False{},Core.idx_eq(n,d,Core.core_root(n,m)),True{},
            Equal.sym(Bool,Core.idx_eq(n,d,Core.core_root(n,m)),False{},heq_root),
            Core.idx_eq_complete(n,d,Core.core_root(n,m),heq))))
      +r_basic_d: {Core.row_ref(n,m,d) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(n)>} =
        Core.supported_abstract_ref_basic(n,m,sup,d,habs)
      Logic.false_true(Equal.trans(Bool,False{},
        ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),True{},
        Equal.sym(Bool,ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),False{},
          Equal.cong(FamilyRef.Reference<Index.At(n)>,Bool,
            z => ShapeRoles.reference(FamilyRef.kind(Index.At(n),z)),
            Core.row_ref(n,m,d),FamilyRef.Basic{},r_basic_d)),
        hr))

def reference_has_parent_opt(+n: Nat, +m: Core.Core<n>,
    +wf: Core.WellFormed<n,m>, +sup: Core.Supported<n,m>,
    +d: Index.At(n),
    +opt: Maybe<&2,Index.At(n)>,
    hopt: {Core.row_parent(n,m,d) == opt : Maybe<&2,Index.At(n)>},
    hr: {ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))) == True{} : Bool}) ->
    {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool}:
  match opt:
    case Some{p}:
      parent_some_present(n,Core.row_parent(n,m,d),p,hopt)
    case None{}:
      Index.absurd({FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool},
        ref_has_parent_none_wf(n,m,wf,sup,d,hopt,hr,
          Core.idx_eq(n,d,Core.core_root(n,m)),{==}))

def reference_has_parent(+n: Nat, +m: Core.Core<n>,
    +wf: Core.WellFormed<n,m>, +sup: Core.Supported<n,m>,
    +d: Index.At(n),
    hr: {ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))) == True{} : Bool}) ->
    {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool}:
  reference_has_parent_opt(n,m,wf,sup,d,Core.row_parent(n,m,d),{==},hr)

# [impl->req~clafer-structural-satisfaction~1]
def LocalConditions(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>) -> Type:
  Structural.Inherits(n,U,m,s) &
  (Structural.Parents(n,U,m,s) &
   (Structural.References(n,U,m,s) &
    (Structural.Keys(n,U,m,s) &
     Structural.Multiplicities(n,U,m,s))))

# [impl->req~clafer-structural-satisfaction~1]
def GlobalConditions(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>) -> Type:
  Structural.Rooted(n,U,m,s) &
  (Structural.Abstracts(n,U,m,s) &
   (Structural.Groups(n,U,m,s) &
    Structural.DeclarationDisjoint(n,U,m,s)))

# [proof->req~clafer-structural-satisfaction~1]
def structural_split_to(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    sat: Structural.StructuralSatisfies<n,U,m,s>) ->
    (Structural.Typed(n,U,m,s) & (GlobalConditions(n,U,m,s) & LocalConditions(n,U,m,s))):
  match sat:
    case Structural.StructuralSatisfies{typed,rooted,inh,abs,pars,refs,keys,mults,grps,dd}:
      (typed,((rooted,(abs,(grps,dd))),(inh,(pars,(refs,(keys,mults))))))

# [proof->req~clafer-structural-satisfaction~1]
def structural_split_of(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    typed: Structural.Typed(n,U,m,s),
    glob: GlobalConditions(n,U,m,s),
    loc: LocalConditions(n,U,m,s)) ->
    Structural.StructuralSatisfies<n,U,m,s>:
  match glob:
    case (rooted,(abs,(grps,dd))):
      match loc:
        case (inh,(pars,(refs,(keys,mults)))):
          Structural.StructuralSatisfies{typed,rooted,inh,abs,pars,refs,keys,mults,grps,dd}

# ============================================================================
# Section 2: Reflection Helpers & Local Formula Bank Correspondence
# ============================================================================

def ArrowSetValued(-U: Data, arrow: Arrow.Code<U>) -> Type:
  match arrow:
    case Arrow.Code{s,t,H,I,q,k}:
      Unary.SetValued(Vertex.Carrier(U,s),Vertex.Carrier(U,t),
        Vertex.Box<H>,Vertex.Box<I>,
        Arrow.wrap_span(Vertex.Carrier(U,s),Vertex.Carrier(U,t),H,q),
        Arrow.wrap_key(H,I,k))

def arrow_set_transport(-U: Data, +before: Arrow.Code<U>, -after: Arrow.Code<U>,
    same: {before == after : Arrow.Code<U>}, proof: ArrowSetValued(U,before)) ->
    ArrowSetValued(U,after):
  %same : ArrowSetValued(U,_)
  proof

def packet_set_valued(-U: Data, +packet: Packet.Unary<U>, proof: Dispatch.set_valued(U,packet)) ->
    ArrowSetValued(U,Packet.unary_edge(U,packet,Unit{})):
  match packet:
    case Packet.Unary{s,t,Packet.Edge{H,I,q,k}}: proof

def unary_packet_equal(-U: Data, +packet: Packet.Unary<U>,
    -diagram: Graph.Code<Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>>,
    same: {Packet.unary_code(U,packet) == diagram : Graph.Code<Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>>}) ->
    Graph.Same(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,Packet.unary_code(U,packet),diagram):
  %same : Graph.Same(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,Packet.unary_code(U,packet),_)
  Graph.refl(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,Packet.unary_code(U,packet))

def unary_selected_equal(-U: Data, +packet: Packet.Unary<U>,
    +binding: Graph.Code<Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>>, +target: Arrow.Code<U>,
    selected: Fn.At(Unit,Arrow.Code<U>,Graph.edge_code(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,binding),Unit{},target),
    same: Graph.Same(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,Packet.unary_code(U,packet),binding)) ->
    {Packet.unary_edge(U,packet,Unit{}) == target : Arrow.Code<U>}:
  match packet binding:
    case Packet.Unary{s,t,e} Graph.Code{v,Fn.Code{f}}:
      match same:
        case (vertices,edges):
          Equal.trans(Arrow.Code<U>,Packet.edge(U,s,t,e),f(Unit{}),target,
            edges(Unit{}),Equal.sym(Arrow.Code<U>,target,f(Unit{}),selected))

def primitive_set_valued(-U: Data,
    +diagram: Graph.Code<Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>>,
    +binding: Graph.Code<Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>>,
    +target: Arrow.Code<U>,
    selected: Fn.At(Unit,Arrow.Code<U>,Graph.edge_code(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,binding),Unit{},target),
    equal: Graph.Same(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,diagram,binding),
    evidence: Concrete.Primitive<U,Builtin.SetValued{},diagram>) -> ArrowSetValued(U,target):
  match evidence:
    case Concrete.Primitive{packet,same,admission,proof}:
      arrow_set_transport(U,Packet.unary_edge(U,packet,Unit{}),target,
        unary_selected_equal(U,packet,binding,target,selected,
          Graph.trans(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,
            Packet.unary_code(U,packet),diagram,binding,
            unary_packet_equal(U,packet,diagram,same),equal)),
        packet_set_valued(U,packet,proof))

def reflect_set_valued(-U: Data,
    +binding: Graph.Code<Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>>,
    +target: Arrow.Code<U>,
    selected: Fn.At(Unit,Arrow.Code<U>,Graph.edge_code(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,binding),Unit{},target),
    evidence: Concrete.Meaning(U,Builtin.SetValued{},binding)) -> ArrowSetValued(U,target):
  Envelope.fold(Builtin.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>,
    Concrete.primitive(U),ArrowSetValued(U,target),Builtin.SetValued{},binding,
    diagram => original => equal => primitive_set_valued(U,diagram,binding,target,selected,equal,original),
    evidence)

def ArrowTargetMult(-U: Data, range: Builtin.Range, arrow: Arrow.Code<U>) -> Type:
  match arrow:
    case Arrow.Code{s,t,H,I,q,k}:
      Multiplicity.TargetMultiplicity(Vertex.Carrier(U,s),Vertex.Carrier(U,t),
        Vertex.Box<H>,Vertex.Box<I>,
        Arrow.wrap_span(Vertex.Carrier(U,s),Vertex.Carrier(U,t),H,q),
        Arrow.wrap_key(H,I,k),range)

def arrow_mult_transport(-U: Data, +range: Builtin.Range,
    +before: Arrow.Code<U>, -after: Arrow.Code<U>,
    same: {before == after : Arrow.Code<U>}, proof: ArrowTargetMult(U,range,before)) ->
    ArrowTargetMult(U,range,after):
  %same : ArrowTargetMult(U,range,_)
  proof

def packet_target_mult(-U: Data, +range: Builtin.Range, +packet: Packet.Unary<U>,
    proof: Dispatch.target_multiplicity(U,range,packet)) ->
    ArrowTargetMult(U,range,Packet.unary_edge(U,packet,Unit{})):
  match packet:
    case Packet.Unary{s,t,Packet.Edge{H,I,q,k}}: proof

def primitive_target_mult(-U: Data, +range: Builtin.Range,
    +diagram: Graph.Code<Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>>,
    +binding: Graph.Code<Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>>,
    +target: Arrow.Code<U>,
    selected: Fn.At(Unit,Arrow.Code<U>,Graph.edge_code(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,binding),Unit{},target),
    equal: Graph.Same(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,diagram,binding),
    evidence: Concrete.Primitive<U,Builtin.TargetMultiplicity{range},diagram>) ->
    ArrowTargetMult(U,range,target):
  match evidence:
    case Concrete.Primitive{packet,same,admission,proof}:
      arrow_mult_transport(U,range,Packet.unary_edge(U,packet,Unit{}),target,
        unary_selected_equal(U,packet,binding,target,selected,
          Graph.trans(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,
            Packet.unary_code(U,packet),diagram,binding,
            unary_packet_equal(U,packet,diagram,same),equal)),
        packet_target_mult(U,range,packet,proof))

def reflect_target_mult(-U: Data, +range: Builtin.Range,
    +binding: Graph.Code<Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>>,
    +target: Arrow.Code<U>,
    selected: Fn.At(Unit,Arrow.Code<U>,Graph.edge_code(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,binding),Unit{},target),
    evidence: Concrete.Meaning(U,Builtin.TargetMultiplicity{range},binding)) ->
    ArrowTargetMult(U,range,target):
  Envelope.fold(Builtin.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>,
    Concrete.primitive(U),ArrowTargetMult(U,range,target),Builtin.TargetMultiplicity{range},binding,
    diagram => original => equal => primitive_target_mult(U,range,diagram,binding,target,selected,equal,original),
    evidence)

def ArrowInclusion(-U: Data, arrow: Arrow.Code<U>) -> Type:
  match arrow:
    case Arrow.Code{s,t,H,I,q,k}:
      LawInclusion.Inclusion(U,Vertex.Carrier(U,s),Vertex.Carrier(U,t),
        Vertex.Box<H>,Vertex.Box<I>,
        Arrow.wrap_span(Vertex.Carrier(U,s),Vertex.Carrier(U,t),H,q),
        Arrow.wrap_key(H,I,k),
        Vertex.embedding(U,s),Vertex.embedding(U,t))

def arrow_incl_transport(-U: Data, +before: Arrow.Code<U>, -after: Arrow.Code<U>,
    same: {before == after : Arrow.Code<U>}, proof: ArrowInclusion(U,before)) ->
    ArrowInclusion(U,after):
  %same : ArrowInclusion(U,_)
  proof

def packet_inclusion(-U: Data, +packet: Packet.Unary<U>, proof: Dispatch.inclusion(U,packet)) ->
    ArrowInclusion(U,Packet.unary_edge(U,packet,Unit{})):
  match packet:
    case Packet.Unary{s,t,Packet.Edge{H,I,q,k}}: proof

def primitive_inclusion(-U: Data,
    +diagram: Graph.Code<Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>>,
    +binding: Graph.Code<Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>>,
    +target: Arrow.Code<U>,
    selected: Fn.At(Unit,Arrow.Code<U>,Graph.edge_code(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,binding),Unit{},target),
    equal: Graph.Same(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,diagram,binding),
    evidence: Concrete.Primitive<U,Builtin.Inclusion{},diagram>) -> ArrowInclusion(U,target):
  match evidence:
    case Concrete.Primitive{packet,same,admission,proof}:
      arrow_incl_transport(U,Packet.unary_edge(U,packet,Unit{}),target,
        unary_selected_equal(U,packet,binding,target,selected,
          Graph.trans(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,
            Packet.unary_code(U,packet),diagram,binding,
            unary_packet_equal(U,packet,diagram,same),equal)),
        packet_inclusion(U,packet,proof))

def reflect_inclusion(-U: Data,
    +binding: Graph.Code<Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>>,
    +target: Arrow.Code<U>,
    selected: Fn.At(Unit,Arrow.Code<U>,Graph.edge_code(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,binding),Unit{},target),
    evidence: Concrete.Meaning(U,Builtin.Inclusion{},binding)) -> ArrowInclusion(U,target):
  Envelope.fold(Builtin.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>,
    Concrete.primitive(U),ArrowInclusion(U,target),Builtin.Inclusion{},binding,
    diagram => original => equal => primitive_inclusion(U,diagram,binding,target,selected,equal,original),
    evidence)

# Packet admission helpers for Unary, Opposite, Triangle, and FanOut<U,2n>.
def unary_packet_admitted(-U: Data, +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>,
    +e: Packet.Edge<U,s_v,t_v>,
    vs: Vertex.Valid(U,s_v), vt: Vertex.Valid(U,t_v),
    ve: Arrow.Valid(U,Packet.edge(U,s_v,t_v,e))) ->
    Binding.Valid(U,Arity.Unary,Unit,Arity.unary(),Packet.unary_code(U,Packet.Unary{s_v,t_v,e})):
  match e:
    case Packet.Edge{H,I,q,k}:
      UnaryPacket.admitted(U,Arrow.Code{s_v,t_v,H,I,q,k},(vs,vt),ve)

def opp_map_v(-U: Data, +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>,
    +ef: Packet.Edge<U,s_v,t_v>, +eb: Packet.Edge<U,t_v,s_v>, +x: Arity.Opposite) ->
    (&w: Vertex.Code<U> -> {w == Packet.opposite_vertex(U,Packet.Opposite{s_v,t_v,ef,eb},x) : Vertex.Code<U>}):
  match x:
    case Arity.Left{}: (s_v,{==})
    case Arity.Right{}: (t_v,{==})

def opp_map_e(-U: Data, +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>,
    +ef: Packet.Edge<U,s_v,t_v>, +eb: Packet.Edge<U,t_v,s_v>, +b: Bool) ->
    Graph.EdgeAt(Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>,
      Arity.opposite(),Binding.shape(U),Packet.opposite_code(U,Packet.Opposite{s_v,t_v,ef,eb}),b):
  match ef eb b:
    case Packet.Edge{H,I,q,k} Packet.Edge{K,J,r,l} False{}:
      (Arrow.Code{s_v,t_v,H,I,q,k},({==},({==},{==})))
    case Packet.Edge{H,I,q,k} Packet.Edge{K,J,r,l} True{}:
      (Arrow.Code{t_v,s_v,K,J,r,l},({==},({==},{==})))

def opp_vat(-U: Data, +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>,
    +ef: Packet.Edge<U,s_v,t_v>, +eb: Packet.Edge<U,t_v,s_v>,
    valid: Vertex.Valid(U,s_v) & Vertex.Valid(U,t_v), +x: Arity.Opposite) ->
    Binding.VertexAt(U,Arity.Opposite,
      Graph.vertex_code(Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>,
        Packet.opposite_code(U,Packet.Opposite{s_v,t_v,ef,eb})),x):
  match valid:
    case (vs,vt):
      match x:
        case Arity.Left{}: (s_v,({==},vs))
        case Arity.Right{}: (t_v,({==},vt))

def opp_eat(-U: Data, +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>,
    +ef: Packet.Edge<U,s_v,t_v>, +eb: Packet.Edge<U,t_v,s_v>,
    valid: Arrow.Valid(U,Packet.edge(U,s_v,t_v,ef)) & Arrow.Valid(U,Packet.edge(U,t_v,s_v,eb)),
    +b: Bool) ->
    Binding.ArrowAt(U,Bool,
      Graph.edge_code(Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>,
        Packet.opposite_code(U,Packet.Opposite{s_v,t_v,ef,eb})),b):
  match valid:
    case (vf,vb):
      match b:
        case False{}: (Packet.edge(U,s_v,t_v,ef),({==},vf))
        case True{}: (Packet.edge(U,t_v,s_v,eb),({==},vb))

def opposite_packet_admitted(-U: Data, +s_v: Vertex.Code<U>, +t_v: Vertex.Code<U>,
    +ef: Packet.Edge<U,s_v,t_v>, +eb: Packet.Edge<U,t_v,s_v>,
    vs: Vertex.Valid(U,s_v), vt: Vertex.Valid(U,t_v),
    vf: Arrow.Valid(U,Packet.edge(U,s_v,t_v,ef)),
    vb: Arrow.Valid(U,Packet.edge(U,t_v,s_v,eb))) ->
    Binding.Valid(U,Arity.Opposite,Bool,Arity.opposite(),
      Packet.opposite_code(U,Packet.Opposite{s_v,t_v,ef,eb})):
  ((x => opp_map_v(U,s_v,t_v,ef,eb,x),
    b => opp_map_e(U,s_v,t_v,ef,eb,b)),
   (x => opp_vat(U,s_v,t_v,ef,eb,(vs,vt),x),
    b => opp_eat(U,s_v,t_v,ef,eb,(vf,vb),b)))

def tri_map_v(-U: Data, +a_v: Vertex.Code<U>, +b_v: Vertex.Code<U>, +c_v: Vertex.Code<U>,
    +el: Packet.Edge<U,a_v,b_v>, +er: Packet.Edge<U,b_v,c_v>, +ed: Packet.Edge<U,a_v,c_v>,
    +x: Arity.Triangle) ->
    (&w: Vertex.Code<U> -> {w == Packet.triangle_vertex(U,Packet.Triangle{a_v,b_v,c_v,el,er,ed},x) : Vertex.Code<U>}):
  match x:
    case Arity.First{}: (a_v,{==})
    case Arity.Middle{}: (b_v,{==})
    case Arity.Last{}: (c_v,{==})

def tri_map_e(-U: Data, +a_v: Vertex.Code<U>, +b_v: Vertex.Code<U>, +c_v: Vertex.Code<U>,
    +el: Packet.Edge<U,a_v,b_v>, +er: Packet.Edge<U,b_v,c_v>, +ed: Packet.Edge<U,a_v,c_v>,
    +e: Arity.TriangleEdge) ->
    Graph.EdgeAt(Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>,
      Arity.triangle(),Binding.shape(U),Packet.triangle_code(U,Packet.Triangle{a_v,b_v,c_v,el,er,ed}),e):
  match el er ed e:
    case Packet.Edge{H,I,q,k} Packet.Edge{K,J,r,l} Packet.Edge{M,N,s,o} Arity.FirstArrow{}:
      (Arrow.Code{a_v,b_v,H,I,q,k},({==},({==},{==})))
    case Packet.Edge{H,I,q,k} Packet.Edge{K,J,r,l} Packet.Edge{M,N,s,o} Arity.SecondArrow{}:
      (Arrow.Code{b_v,c_v,K,J,r,l},({==},({==},{==})))
    case Packet.Edge{H,I,q,k} Packet.Edge{K,J,r,l} Packet.Edge{M,N,s,o} Arity.DirectArrow{}:
      (Arrow.Code{a_v,c_v,M,N,s,o},({==},({==},{==})))

def tri_vat(-U: Data, +a_v: Vertex.Code<U>, +b_v: Vertex.Code<U>, +c_v: Vertex.Code<U>,
    +el: Packet.Edge<U,a_v,b_v>, +er: Packet.Edge<U,b_v,c_v>, +ed: Packet.Edge<U,a_v,c_v>,
    valid: Vertex.Valid(U,a_v) & (Vertex.Valid(U,b_v) & Vertex.Valid(U,c_v)),
    +x: Arity.Triangle) ->
    Binding.VertexAt(U,Arity.Triangle,
      Graph.vertex_code(Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>,
        Packet.triangle_code(U,Packet.Triangle{a_v,b_v,c_v,el,er,ed})),x):
  match valid:
    case (va,(vb,vc)):
      match x:
        case Arity.First{}: (a_v,({==},va))
        case Arity.Middle{}: (b_v,({==},vb))
        case Arity.Last{}: (c_v,({==},vc))

def tri_eat(-U: Data, +a_v: Vertex.Code<U>, +b_v: Vertex.Code<U>, +c_v: Vertex.Code<U>,
    +el: Packet.Edge<U,a_v,b_v>, +er: Packet.Edge<U,b_v,c_v>, +ed: Packet.Edge<U,a_v,c_v>,
    valid: Arrow.Valid(U,Packet.edge(U,a_v,b_v,el)) &
      (Arrow.Valid(U,Packet.edge(U,b_v,c_v,er)) & Arrow.Valid(U,Packet.edge(U,a_v,c_v,ed))),
    +e: Arity.TriangleEdge) ->
    Binding.ArrowAt(U,Arity.TriangleEdge,
      Graph.edge_code(Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>,
        Packet.triangle_code(U,Packet.Triangle{a_v,b_v,c_v,el,er,ed})),e):
  match valid:
    case (vl,(vr,vd)):
      match e:
        case Arity.FirstArrow{}: (Packet.edge(U,a_v,b_v,el),({==},vl))
        case Arity.SecondArrow{}: (Packet.edge(U,b_v,c_v,er),({==},vr))
        case Arity.DirectArrow{}: (Packet.edge(U,a_v,c_v,ed),({==},vd))

def triangle_packet_admitted(-U: Data, +a_v: Vertex.Code<U>, +b_v: Vertex.Code<U>, +c_v: Vertex.Code<U>,
    +el: Packet.Edge<U,a_v,b_v>, +er: Packet.Edge<U,b_v,c_v>, +ed: Packet.Edge<U,a_v,c_v>,
    va: Vertex.Valid(U,a_v), vb: Vertex.Valid(U,b_v), vc: Vertex.Valid(U,c_v),
    vl: Arrow.Valid(U,Packet.edge(U,a_v,b_v,el)),
    vr: Arrow.Valid(U,Packet.edge(U,b_v,c_v,er)),
    vd: Arrow.Valid(U,Packet.edge(U,a_v,c_v,ed))) ->
    Binding.Valid(U,Arity.Triangle,Arity.TriangleEdge,Arity.triangle(),
      Packet.triangle_code(U,Packet.Triangle{a_v,b_v,c_v,el,er,ed})):
  ((x => tri_map_v(U,a_v,b_v,c_v,el,er,ed,x),
    e => tri_map_e(U,a_v,b_v,c_v,el,er,ed,e)),
   (x => tri_vat(U,a_v,b_v,c_v,el,er,ed,(va,(vb,vc)),x),
    e => tri_eat(U,a_v,b_v,c_v,el,er,ed,(vl,(vr,vd)),e)))

def key_map_v(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +v: Arity.Fan<Index.At(2n)>) ->
    (&w: Vertex.Code<U> ->
      {w == Packet.fan_vertex(U,Index.At(2n),
         Structural.head_at(n,U,s,d),
         PairPacket.member(U,
           Structural.head_at(n,U,s,Interpret.parent_or_self(n,m,d)),
           Structural.head_at(n,U,s,Interpret.target_or_self(n,m,d))),
         v) : Vertex.Code<U>}):
  match v:
    case Arity.Center{}: (Structural.head_at(n,U,s,d),{==})
    case Arity.Member{Index.ZeroIndex{}}: (Structural.head_at(n,U,s,Interpret.parent_or_self(n,m,d)),{==})
    case Arity.Member{Index.NextIndex{Index.ZeroIndex{}}}: (Structural.head_at(n,U,s,Interpret.target_or_self(n,m,d)),{==})
    case Arity.Member{Index.NextIndex{Index.NextIndex{emp}}}:
      Index.absurd(&w: Vertex.Code<U> -> {w == Packet.fan_vertex(U,Index.At(2n),Structural.head_at(n,U,s,d),PairPacket.member(U,Structural.head_at(n,U,s,Interpret.parent_or_self(n,m,d)),Structural.head_at(n,U,s,Interpret.target_or_self(n,m,d))),Arity.Member{Index.NextIndex{Index.NextIndex{emp}}}) : Vertex.Code<U>},emp)

def key_map_e(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +i: Index.At(2n)) ->
    Graph.EdgeAt(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<U>,Arrow.Code<U>,
      Arity.fan_out(2n),Binding.shape(U),Packet.fan_out_code(U,2n,Interpret.key_packet(n,U,m,s,d)),i):
  match i:
    case Index.ZeroIndex{}: (Interpret.parent_arrow(n,U,m,s,d),({==},({==},{==})))
    case Index.NextIndex{Index.ZeroIndex{}}: (Interpret.deref_arrow(n,U,m,s,d),({==},({==},{==})))
    case Index.NextIndex{Index.NextIndex{emp}}:
      Index.absurd(Graph.EdgeAt(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<U>,Arrow.Code<U>,Arity.fan_out(2n),Binding.shape(U),Packet.fan_out_code(U,2n,Interpret.key_packet(n,U,m,s,d)),Index.NextIndex{Index.NextIndex{emp}}),emp)

def key_vat(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), adm1: Structural.Admitted(n,U,s), +v: Arity.Fan<Index.At(2n)>) ->
    Binding.VertexAt(U,Arity.Fan<Index.At(2n)>,
      Graph.vertex_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<U>,Arrow.Code<U>,
        Packet.fan_out_code(U,2n,Interpret.key_packet(n,U,m,s,d))),v):
  match v:
    case Arity.Center{}: (Structural.head_at(n,U,s,d),({==},adm1(d)))
    case Arity.Member{Index.ZeroIndex{}}:
      (Structural.head_at(n,U,s,Interpret.parent_or_self(n,m,d)),({==},adm1(Interpret.parent_or_self(n,m,d))))
    case Arity.Member{Index.NextIndex{Index.ZeroIndex{}}}:
      (Structural.head_at(n,U,s,Interpret.target_or_self(n,m,d)),({==},adm1(Interpret.target_or_self(n,m,d))))
    case Arity.Member{Index.NextIndex{Index.NextIndex{emp}}}:
      Index.absurd(Binding.VertexAt(U,Arity.Fan<Index.At(2n)>,Graph.vertex_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<U>,Arrow.Code<U>,Packet.fan_out_code(U,2n,Interpret.key_packet(n,U,m,s,d))),Arity.Member{Index.NextIndex{Index.NextIndex{emp}}}),emp)

def key_eat(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    adm2: Structural.Admitted(n,U,s), adm3: Structural.Admitted(n,U,s),
    +i: Index.At(2n)) ->
    Binding.ArrowAt(U,Index.At(2n),
      Graph.edge_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<U>,Arrow.Code<U>,
        Packet.fan_out_code(U,2n,Interpret.key_packet(n,U,m,s,d))),i):
  match i:
    case Index.ZeroIndex{}:
      (Interpret.parent_arrow(n,U,m,s,d),
       ({==},Interpret.parent_arrow_valid(n,U,m,s,d,adm2(d),adm3(Interpret.parent_or_self(n,m,d)))))
    case Index.NextIndex{Index.ZeroIndex{}}:
      (Interpret.deref_arrow(n,U,m,s,d),
       ({==},Interpret.deref_arrow_valid(n,U,m,s,d,adm2(d),adm3(Interpret.target_or_self(n,m,d)))))
    case Index.NextIndex{Index.NextIndex{emp}}:
      Index.absurd(Binding.ArrowAt(U,Index.At(2n),Graph.edge_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<U>,Arrow.Code<U>,Packet.fan_out_code(U,2n,Interpret.key_packet(n,U,m,s,d))),Index.NextIndex{Index.NextIndex{emp}}),emp)

def key_packet_admitted(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    adm1: Structural.Admitted(n,U,s),
    adm2: Structural.Admitted(n,U,s),
    adm3: Structural.Admitted(n,U,s)) ->
    Binding.Valid(U,Arity.Fan<Index.At(2n)>,Index.At(2n),Arity.fan_out(2n),
      Packet.fan_out_code(U,2n,Interpret.key_packet(n,U,m,s,d))):
  ((v => key_map_v(n,U,m,s,d,v),
    i => key_map_e(n,U,m,s,d,i)),
   (v => key_vat(n,U,m,s,d,adm1,v),
    i => key_eat(n,U,m,s,d,adm2,adm3,i)))

# Core family live & role endpoints for LocalBank admission.
def core_family_live(+n: Nat, +m: Core.Core<n>) ->
    Family.Live(Index.At(n),Core.core_family(n,m)):
  c => (Core.row_at(n,m,c),{==})

def core_role_endpoints(+n: Nat, +m: Core.Core<n>) ->
    Roles.Endpoints(Index.At(n),Index.At(n),Core.core_family(n,m),
      LocalBank.roles(Index.At(n),Core.core_family(n,m))):
  (e => (Roles.source_function(Index.At(n),Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),
           c => slot => Canonical.vertex(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),c,slot),e),
         {==}),
   e => (Roles.target_function(Index.At(n),Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),
           c => slot => Canonical.vertex(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),c,slot),e),
         {==}))

def local_formula(+n: Nat, +m: Core.Core<n>,
    +id: LocalId.LocalId<Index.At(n),Core.core_family(n,m)>) ->
    Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,
      Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>>:
  LocalBank.formula_at(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),id)

def local_formula_valid(+n: Nat, +m: Core.Core<n>,
    +id: LocalId.LocalId<Index.At(n),Core.core_family(n,m)>) ->
    Formula.Valid(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,
      Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      LocalBank.graph(Index.At(n),Core.core_family(n,m)),
      local_formula(n,m,id)):
  Bank.binding_observed(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,
    Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
    LocalBank.graph(Index.At(n),Core.core_family(n,m)),
    local_formula(n,m,id),
    LocalBank.admit_at(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),id,
      core_family_live(n,m),core_role_endpoints(n,m)))

def formula_live_of(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
    -arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -V: Data, -E: Data, +target: Graph.Shape<V,E>,
    +f: Formula.Code<S,A,R,V,E>,
    fv: Formula.Valid(S,A,R,arity,V,E,target,f)) ->
    FormulaSatisfaction.Live(S,A,R,V,E,f):
  match f:
    case Formula.Formula{p,b}:
      Graph.realizes(A(p),R(p),V,E,arity(p),target,b,fv)

def local_formula_live(+n: Nat, +m: Core.Core<n>,
    +id: LocalId.LocalId<Index.At(n),Core.core_family(n,m)>) ->
    FormulaSatisfaction.Live(Builtin.Symbol,Arity.vertices,Arity.edges,
      Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      local_formula(n,m,id)):
  formula_live_of(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,
    Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
    LocalBank.graph(Index.At(n),Core.core_family(n,m)),
    local_formula(n,m,id),
    local_formula_valid(n,m,id))

def LocalIsModel(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  Model.IsModel(
    Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,
    Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
    Vertex.Code<U>,Arrow.Code<U>,
    LocalBank.graph(Index.At(n),Core.core_family(n,m)),
    BankCode.Member(Index.At(n),Index.At(n),
      FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      LocalId.LocalId<Index.At(n),Core.core_family(n,m)>,
      Builtin.Symbol,Arity.vertices,Arity.edges,
      LocalBank.code(Index.At(n),Core.core_family(n,m))),
    Concrete.Meaning(U),
    g)

def model_holds_of(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
    -arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -V: Data, -E: Data, -W: Data, -F: Data,
    -target: Graph.Shape<V,E>,
    -declared: @p: S -> Graph.Code<A(p),R(p),V,E> -> Type,
    -meaning: @p: S -> Graph.Code<A(p),R(p),W,F> -> Type,
    +g: Graph.Code<V,E,W,F>,
    model: Model.IsModel(S,A,R,arity,V,E,W,F,target,declared,meaning,g),
    +f: Formula.Code<S,A,R,V,E>,
    fv: Formula.Valid(S,A,R,arity,V,E,target,f),
    mem: declared(Formula.symbol(S,A,R,V,E,f),Formula.binding(S,A,R,V,E,f))) ->
    FormulaSatisfaction.At(S,A,R,V,E,W,F,meaning,g,f):
  match f:
    case Formula.Formula{p,b}:
      model(p,b,(fv,mem))

def local_holds_at(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      Vertex.Code<U>,Arrow.Code<U>>,
    model: LocalIsModel(n,U,m,g),
    +id: LocalId.LocalId<Index.At(n),Core.core_family(n,m)>) ->
    FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
      Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),g,local_formula(n,m,id)):
  +f: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,
    Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>> = local_formula(n,m,id)
  model_holds_of(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,
    Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
    Vertex.Code<U>,Arrow.Code<U>,
    LocalBank.graph(Index.At(n),Core.core_family(n,m)),
    BankCode.Member(Index.At(n),Index.At(n),
      FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      LocalId.LocalId<Index.At(n),Core.core_family(n,m)>,
      Builtin.Symbol,Arity.vertices,Arity.edges,
      LocalBank.code(Index.At(n),Core.core_family(n,m))),
    Concrete.Meaning(U),
    g,model,f,
    local_formula_valid(n,m,id),
    BankCode.contains(Index.At(n),Index.At(n),
      FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      LocalId.LocalId<Index.At(n),Core.core_family(n,m)>,
      Builtin.Symbol,Arity.vertices,Arity.edges,
      LocalBank.code(Index.At(n),Core.core_family(n,m)),id,f,{==}))

def formula_same_of_equal(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
    +f: Formula.Code<S,A,R,V,E>, -g: Formula.Code<S,A,R,V,E>,
    eq: {f == g : Formula.Code<S,A,R,V,E>}) -> Formula.Same(S,A,R,V,E,f,g):
  %eq : Formula.Same(S,A,R,V,E,f,_)
  Formula.refl(S,A,R,V,E,f)

def local_is_model_entry(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      Vertex.Code<U>,Arrow.Code<U>>,
    by_id: @+id: LocalId.LocalId<Index.At(n),Core.core_family(n,m)> ->
      FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
        Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
        Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),g,local_formula(n,m,id)),
    +p: Builtin.Symbol,
    +b: Graph.Code<Arity.vertices(p),Arity.edges(p),
      Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>>,
    +id: LocalId.LocalId<Index.At(n),Core.core_family(n,m)>,
    +f: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,
      Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>>,
    heq: {f == local_formula(n,m,id) :
      Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,
        Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>>},
    same: Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,
      Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      f,Formula.Formula{p,b})) ->
    Semantics.CodeSatisfies(Builtin.Symbol,Arity.vertices,Arity.edges,
      Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),p,b,g):
  same_id: Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,
      Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      local_formula(n,m,id),Formula.Formula{p,b}) =
    FormulaEquality.trans(Builtin.Symbol,Arity.vertices,Arity.edges,
      Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      local_formula(n,m,id),f,Formula.Formula{p,b},
      formula_same_of_equal(Builtin.Symbol,Arity.vertices,Arity.edges,
        Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
        local_formula(n,m,id),f,
        Equal.sym(Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,
          Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>>,
          f,local_formula(n,m,id),heq)),
      same)
  FormulaSatisfaction.transport(Builtin.Symbol,Arity.vertices,Arity.edges,
    Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
    Vertex.Code<U>,Arrow.Code<U>,
    Concrete.Meaning(U),Concrete.respects(U),g,
    local_formula(n,m,id),Formula.Formula{p,b},
    local_formula_live(n,m,id),same_id,by_id(id))

def local_is_model_step(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      Vertex.Code<U>,Arrow.Code<U>>,
    by_id: @+id: LocalId.LocalId<Index.At(n),Core.core_family(n,m)> ->
      FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
        Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
        Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),g,local_formula(n,m,id)),
    +p: Builtin.Symbol,
    +b: Graph.Code<Arity.vertices(p),Arity.edges(p),
      Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>>,
    dec: Diagram.Declared(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,
      Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      LocalBank.graph(Index.At(n),Core.core_family(n,m)),
      BankCode.Member(Index.At(n),Index.At(n),
        FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
        LocalId.LocalId<Index.At(n),Core.core_family(n,m)>,
        Builtin.Symbol,Arity.vertices,Arity.edges,
        LocalBank.code(Index.At(n),Core.core_family(n,m))),
      p,b)) ->
    Semantics.CodeSatisfies(Builtin.Symbol,Arity.vertices,Arity.edges,
      Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),p,b,g):
  match dec:
    case (valid_b,(id,(f,(heq,same)))):
      local_is_model_entry(n,U,m,g,by_id,p,b,id,f,heq,same)

def local_is_model_of_ids(+n: Nat, -U: Data, +m: Core.Core<n>,
    +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      Vertex.Code<U>,Arrow.Code<U>>,
    by_id: @+id: LocalId.LocalId<Index.At(n),Core.core_family(n,m)> ->
      FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
        Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
        Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),g,local_formula(n,m,id))) ->
    LocalIsModel(n,U,m,g):
  p => b => dec => local_is_model_step(n,U,m,g,by_id,p,b,dec)

# Exact Graph.Same equalities between packets and interpreted LocalId bindings.
def ordinary_packet(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), map: Family.MapBox<Index.At(n),Core.row_fn(n,m),d>) -> Packet.Unary<U>:
  match map:
    case Family.MapBox{Slots.HeadMap{p}}: Interpret.head_packet(n,U,m,s,d)
    case Family.MapBox{Slots.ParentMap{p}}: Interpret.parent_packet(n,U,m,s,d)
    case Family.MapBox{Slots.DereferenceMap{r}}: Interpret.deref_packet(n,U,m,s,d)
    case Family.MapBox{Slots.TargetMap{p,r}}: Interpret.target_packet(n,U,m,s,d)

def ordinary_packet_admitted(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +map: Family.MapBox<Index.At(n),Core.row_fn(n,m),d>,
    adm1: Structural.Admitted(n,U,s),
    adm2: Structural.Admitted(n,U,s),
    adm3: Structural.Admitted(n,U,s),
    adm4: Structural.Admitted(n,U,s)) ->
    Binding.Valid(U,Arity.Unary,Unit,Arity.unary(),
      Packet.unary_code(U,ordinary_packet(n,U,m,s,d,map))):
  match map:
    case Family.MapBox{Slots.HeadMap{p}}:
      +pos: Index.At(n) = Interpret.parent_or_self(n,m,d)
      unary_packet_admitted(U,Structural.head_at(n,U,s,pos),Structural.head_at(n,U,s,d),
        Interpret.head_edge(n,U,m,s,d),adm1(pos),adm2(d),
        Interpret.head_arrow_valid(n,U,m,s,d,adm3(pos),adm4(d)))
    case Family.MapBox{Slots.ParentMap{p}}:
      +pos: Index.At(n) = Interpret.parent_or_self(n,m,d)
      unary_packet_admitted(U,Structural.head_at(n,U,s,d),Structural.head_at(n,U,s,pos),
        Interpret.parent_edge(n,U,m,s,d),adm1(d),adm2(pos),
        Interpret.parent_arrow_valid(n,U,m,s,d,adm3(d),adm4(pos)))
    case Family.MapBox{Slots.DereferenceMap{r}}:
      +tos: Index.At(n) = Interpret.target_or_self(n,m,d)
      unary_packet_admitted(U,Structural.head_at(n,U,s,d),Structural.head_at(n,U,s,tos),
        Interpret.deref_edge(n,U,m,s,d),adm1(d),adm2(tos),
        Interpret.deref_arrow_valid(n,U,m,s,d,adm3(d),adm4(tos)))
    case Family.MapBox{Slots.TargetMap{p,r}}:
      +pos: Index.At(n) = Interpret.parent_or_self(n,m,d)
      +tos: Index.At(n) = Interpret.target_or_self(n,m,d)
      unary_packet_admitted(U,Structural.head_at(n,U,s,pos),Structural.head_at(n,U,s,tos),
        Interpret.target_edge(n,U,m,s,d),adm1(pos),adm2(tos),
        Interpret.target_arrow_valid(n,U,m,s,d,adm3(pos),adm4(tos)))

def ordinary_binding_same_v(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +map: Family.MapBox<Index.At(n),Core.row_fn(n,m),d>, +v: Arity.Unary) ->
    {Packet.unary_vertex(U,ordinary_packet(n,U,m,s,d,map),v) ==
     Structural.head_at(n,U,s,
       SchemaArrow.endpoint(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
         Roles.source_function(Index.At(n),Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),
           y => sl => Canonical.vertex(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),y,sl)),
         Roles.target_function(Index.At(n),Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),
           y => sl => Canonical.vertex(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),y,sl)),
         FamOcc.Ordinary{d,map},v)) : Vertex.Code<U>}:
  match map v:
    case Family.MapBox{Slots.HeadMap{p}} Arity.Source{}: {==}
    case Family.MapBox{Slots.HeadMap{p}} Arity.Target{}: {==}
    case Family.MapBox{Slots.ParentMap{p}} Arity.Source{}: {==}
    case Family.MapBox{Slots.ParentMap{p}} Arity.Target{}: {==}
    case Family.MapBox{Slots.DereferenceMap{r}} Arity.Source{}: {==}
    case Family.MapBox{Slots.DereferenceMap{r}} Arity.Target{}: {==}
    case Family.MapBox{Slots.TargetMap{p,r}} Arity.Source{}: {==}
    case Family.MapBox{Slots.TargetMap{p,r}} Arity.Target{}: {==}

def ordinary_binding_same_e(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +map: Family.MapBox<Index.At(n),Core.row_fn(n,m),d>, +u: Unit) ->
    {Packet.unary_edge(U,ordinary_packet(n,U,m,s,d,map),u) ==
     Interpret.ordinary_arrow(n,U,m,s,d,map) : Arrow.Code<U>}:
  match map u:
    case Family.MapBox{Slots.HeadMap{p}} Unit{}: {==}
    case Family.MapBox{Slots.ParentMap{p}} Unit{}: {==}
    case Family.MapBox{Slots.DereferenceMap{r}} Unit{}: {==}
    case Family.MapBox{Slots.TargetMap{p,r}} Unit{}: {==}

def ordinary_set_binding_same(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +map: Family.MapBox<Index.At(n),Core.row_fn(n,m),d>) ->
    Graph.Same(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,
      Packet.unary_code(U,ordinary_packet(n,U,m,s,d,map)),
      Graph.compose(Arity.Unary,Unit,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
        Vertex.Code<U>,Arrow.Code<U>,
        SchemaArrow.set_valued(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,
          Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Builtins.code(),
          LocalBank.role_graph(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m)),
          FamOcc.Ordinary{d,map}),
        Interpret.interpret_code(n,U,m,s))):
  (v => ordinary_binding_same_v(n,U,m,s,d,map,v),
   u => ordinary_binding_same_e(n,U,m,s,d,map,u))

def ordinary_mult_binding_same(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +map: Family.MapBox<Index.At(n),Core.row_fn(n,m),d>) ->
    Graph.Same(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,
      Packet.unary_code(U,ordinary_packet(n,U,m,s,d,map)),
      Graph.compose(Arity.Unary,Unit,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
        Vertex.Code<U>,Arrow.Code<U>,
        SchemaArrow.binding(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
          LocalBank.role_graph(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m)),
          FamOcc.Ordinary{d,map}),
        Interpret.interpret_code(n,U,m,s))):
  (v => ordinary_binding_same_v(n,U,m,s,d,map,v),
   u => ordinary_binding_same_e(n,U,m,s,d,map,u))

def inclusion_binding_same_v(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +c: Index.At(n), +sbox: FamOcc.SelectedBox<Index.At(n),Core.row_fn(n,m),c>, +v: Arity.Unary) ->
    {Packet.unary_vertex(U,Interpret.inclusion_packet(n,U,m,s,c,sbox),v) ==
     Structural.head_at(n,U,s,
       SchemaArrow.endpoint(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
         Roles.source_function(Index.At(n),Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),
           y => sl => Canonical.vertex(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),y,sl)),
         Roles.target_function(Index.At(n),Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),
           y => sl => Canonical.vertex(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),y,sl)),
         FamOcc.Inclusion{c,sbox},v)) : Vertex.Code<U>}:
  match sbox v:
    case FamOcc.SelectedBox{slot} Arity.Source{}: {==}
    case FamOcc.SelectedBox{slot} Arity.Target{}: {==}

def inclusion_binding_same_e(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +c: Index.At(n), +sbox: FamOcc.SelectedBox<Index.At(n),Core.row_fn(n,m),c>, +u: Unit) ->
    {Packet.unary_edge(U,Interpret.inclusion_packet(n,U,m,s,c,sbox),u) ==
     Interpret.inclusion_arrow(n,U,m,s,c,sbox) : Arrow.Code<U>}:
  match sbox u:
    case FamOcc.SelectedBox{slot} Unit{}: {==}

def inclusion_binding_same(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +c: Index.At(n), +sbox: FamOcc.SelectedBox<Index.At(n),Core.row_fn(n,m),c>) ->
    Graph.Same(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,
      Packet.unary_code(U,Interpret.inclusion_packet(n,U,m,s,c,sbox)),
      Graph.compose(Arity.Unary,Unit,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
        Vertex.Code<U>,Arrow.Code<U>,
        SchemaArrow.inclusion(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,
          Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Builtins.code(),
          LocalBank.role_graph(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m)),
          FamOcc.Inclusion{c,sbox}),
        Interpret.interpret_code(n,U,m,s))):
  (v => inclusion_binding_same_v(n,U,m,s,c,sbox,v),
   u => inclusion_binding_same_e(n,U,m,s,c,sbox,u))

def inverse_binding_same_v(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool},
    +v: Arity.Opposite) ->
    {Packet.opposite_vertex(U,Interpret.inverse_packet(n,U,m,s,d),v) ==
     Structural.head_at(n,U,s,
       Canonical.vertex(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),d,
         Family.ClassBox{ShapeBindings.inverse_vertex(Core.row_shape(n,m,d),
           LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp),v)})) : Vertex.Code<U>}:
  match v:
    case Arity.Left{}: {==}
    case Arity.Right{}: {==}

def inverse_binding_same_e(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool},
    +b: Bool) ->
    {Packet.opposite_edge(U,Interpret.inverse_packet(n,U,m,s,d),b) ==
     Interpret.ordinary_arrow(n,U,m,s,d,
       Family.MapBox{ShapeBindings.inverse_edge(Core.row_shape(n,m,d),
         LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp),b)}) : Arrow.Code<U>}:
  match b:
    case False{}: {==}
    case True{}: {==}

def inverse_binding_same(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool}) ->
    Graph.Same(Arity.Opposite,Bool,Vertex.Code<U>,Arrow.Code<U>,
      Packet.opposite_code(U,Interpret.inverse_packet(n,U,m,s,d)),
      Graph.compose(Arity.Opposite,Bool,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
        Vertex.Code<U>,Arrow.Code<U>,
        Graph.compose(Arity.Opposite,Bool,
          Family.ClassBox<Index.At(n),Core.row_fn(n,m),d>,
          Family.MapBox<Index.At(n),Core.row_fn(n,m),d>,
          Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
          LocalBank.inverse_local(Index.At(n),Core.row_fn(n,m),d,hp),
          LocalBank.role_binding(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),d)),
        Interpret.interpret_code(n,U,m,s))):
  (v => inverse_binding_same_v(n,U,m,s,d,hp,v),
   b => inverse_binding_same_e(n,U,m,s,d,hp,b))

def triangle_binding_same_v(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool},
    +hr: {ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))) == True{} : Bool},
    +v: Arity.Triangle) ->
    {Packet.triangle_vertex(U,Interpret.triangle_packet(n,U,m,s,d),v) ==
     Structural.head_at(n,U,s,
       Canonical.vertex(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),d,
         Family.ClassBox{ShapeBindings.triangle_vertex(Core.row_shape(n,m,d),
           LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp),
           LocalId.to_enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),hr),v)})) : Vertex.Code<U>}:
  match v:
    case Arity.First{}: {==}
    case Arity.Middle{}: {==}
    case Arity.Last{}: {==}

def triangle_binding_same_e(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool},
    +hr: {ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))) == True{} : Bool},
    +e: Arity.TriangleEdge) ->
    {Packet.triangle_edge(U,Interpret.triangle_packet(n,U,m,s,d),e) ==
     Interpret.ordinary_arrow(n,U,m,s,d,
       Family.MapBox{ShapeBindings.triangle_edge(Core.row_shape(n,m,d),
         LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp),
         LocalId.to_enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),hr),e)}) : Arrow.Code<U>}:
  match e:
    case Arity.FirstArrow{}: {==}
    case Arity.SecondArrow{}: {==}
    case Arity.DirectArrow{}: {==}

def triangle_binding_same(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool},
    +hr: {ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))) == True{} : Bool}) ->
    Graph.Same(Arity.Triangle,Arity.TriangleEdge,Vertex.Code<U>,Arrow.Code<U>,
      Packet.triangle_code(U,Interpret.triangle_packet(n,U,m,s,d)),
      Graph.compose(Arity.Triangle,Arity.TriangleEdge,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
        Vertex.Code<U>,Arrow.Code<U>,
        Graph.compose(Arity.Triangle,Arity.TriangleEdge,
          Family.ClassBox<Index.At(n),Core.row_fn(n,m),d>,
          Family.MapBox<Index.At(n),Core.row_fn(n,m),d>,
          Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
          LocalBank.triangle_local(Index.At(n),Core.row_fn(n,m),d,hp,hr),
          LocalBank.role_binding(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),d)),
        Interpret.interpret_code(n,U,m,s))):
  (v => triangle_binding_same_v(n,U,m,s,d,hp,hr,v),
   e => triangle_binding_same_e(n,U,m,s,d,hp,hr,e))

def key_binding_same_v(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    +hk: {FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)) == Syntax.ReferenceSet{} : Syntax.DeclKind},
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool},
    +v: Arity.Fan<Index.At(2n)>) ->
    {Packet.fan_vertex(U,Index.At(2n),Structural.head_at(n,U,s,d),
       PairPacket.member(U,
         Structural.head_at(n,U,s,Interpret.parent_or_self(n,m,d)),
         Structural.head_at(n,U,s,Interpret.target_or_self(n,m,d))),v) ==
     Structural.head_at(n,U,s,
       Canonical.vertex(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),d,
         Family.ClassBox{ShapeBindings.key_vertex(Core.row_shape(n,m,d),
           LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp),
           LocalId.set_reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)),hk),
           v)})) : Vertex.Code<U>}:
  match v:
    case Arity.Center{}: {==}
    case Arity.Member{Index.ZeroIndex{}}: {==}
    case Arity.Member{Index.NextIndex{Index.ZeroIndex{}}}: {==}
    case Arity.Member{Index.NextIndex{Index.NextIndex{emp}}}:
      Index.absurd({Packet.fan_vertex(U,Index.At(2n),Structural.head_at(n,U,s,d),PairPacket.member(U,Structural.head_at(n,U,s,Interpret.parent_or_self(n,m,d)),Structural.head_at(n,U,s,Interpret.target_or_self(n,m,d))),Arity.Member{Index.NextIndex{Index.NextIndex{emp}}}) == Structural.head_at(n,U,s,Canonical.vertex(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),d,Family.ClassBox{ShapeBindings.key_member(Core.row_shape(n,m,d),LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp),LocalId.set_reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)),hk),Index.NextIndex{Index.NextIndex{emp}})})) : Vertex.Code<U>},emp)

def key_binding_same_e(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    +hk: {FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)) == Syntax.ReferenceSet{} : Syntax.DeclKind},
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool},
    +i: Index.At(2n)) ->
    Fn.At(Index.At(2n),Arrow.Code<U>,
      Graph.edge_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<U>,Arrow.Code<U>,
        Packet.fan_out_code(U,2n,Interpret.key_packet(n,U,m,s,d))),
      i,
      Interpret.ordinary_arrow(n,U,m,s,d,
        Family.MapBox{ShapeBindings.key_edge(Core.row_shape(n,m,d),
          LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp),
          LocalId.set_reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)),hk),i)})):
  match i:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{Index.ZeroIndex{}}: {==}
    case Index.NextIndex{Index.NextIndex{emp}}:
      Index.absurd(
        Fn.At(Index.At(2n),Arrow.Code<U>,
          Graph.edge_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<U>,Arrow.Code<U>,
            Packet.fan_out_code(U,2n,Interpret.key_packet(n,U,m,s,d))),
          Index.NextIndex{Index.NextIndex{emp}},
          Interpret.ordinary_arrow(n,U,m,s,d,
            Family.MapBox{ShapeBindings.key_edge(Core.row_shape(n,m,d),
              LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hp),
              LocalId.set_reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)),hk),Index.NextIndex{Index.NextIndex{emp}})})),
        emp)

def key_binding_same(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n),
    +hk: {FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)) == Syntax.ReferenceSet{} : Syntax.DeclKind},
    +hp: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool}) ->
    Graph.Same(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<U>,Arrow.Code<U>,
      Packet.fan_out_code(U,2n,Interpret.key_packet(n,U,m,s,d)),
      Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
        Vertex.Code<U>,Arrow.Code<U>,
        Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),
          Family.ClassBox<Index.At(n),Core.row_fn(n,m),d>,
          Family.MapBox<Index.At(n),Core.row_fn(n,m),d>,
          Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
          LocalBank.key_local(Index.At(n),Core.row_fn(n,m),d,hk,hp),
          LocalBank.role_binding(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),d)),
        Interpret.interpret_code(n,U,m,s))):
  (v => key_binding_same_v(n,U,m,s,d,hk,hp,v),
   Fn.sym(Index.At(2n),Arrow.Code<U>,
     Graph.edge_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<U>,Arrow.Code<U>,
       Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
         Vertex.Code<U>,Arrow.Code<U>,
         Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),
           Family.ClassBox<Index.At(n),Core.row_fn(n,m),d>,
           Family.MapBox<Index.At(n),Core.row_fn(n,m),d>,
           Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
           LocalBank.key_local(Index.At(n),Core.row_fn(n,m),d,hk,hp),
           LocalBank.role_binding(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),d)),
         Interpret.interpret_code(n,U,m,s))),
     Graph.edge_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<U>,Arrow.Code<U>,
       Packet.fan_out_code(U,2n,Interpret.key_packet(n,U,m,s,d))),
     i => key_binding_same_e(n,U,m,s,d,hk,hp,i)))

# Guarded inclusion meaning on interpret_code (Bridge.lean lines 161-170).
def cast_selected_opt(+n: Nat, +m: Core.Core<n>, +c: Index.At(n),
    -s1: Maybe<&2,Index.At(n)>, -s2: Maybe<&2,Index.At(n)>,
    hs: {s1 == s2 : Maybe<&2,Index.At(n)>},
    slot: FamOcc.Selected(Index.At(n),Core.row_fn(n,m),c,s1)) ->
    FamOcc.Selected(Index.At(n),Core.row_fn(n,m),c,s2):
  %hs : FamOcc.Selected(Index.At(n),Core.row_fn(n,m),c,_)
  slot

def data_pair_fst(-A: Data, -B: Data, p: A & B) -> A:
  match p:
    case (a,b): a

def data_pair_snd(-A: Data, -B: Data, p: A & B) -> B:
  match p:
    case (a,b): b

def local_inclusion_dispatch_some(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +sup: Core.Supported<n,m>,
    adm_live: Structural.Admitted(n,U,s),
    adm_inj: Structural.Admitted(n,U,s),
    inherits: Structural.Inherits(n,U,m,s),
    +c: Index.At(n), +e: Index.At(n),
    +hsup: {Core.row_super(n,m,c) == Some{e} : Maybe<&2,Index.At(n)>},
    +role: Shared.Class<
      Slots.Enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,c))),
      Slots.Enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,e))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,c)))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,e))))>) ->
    Dispatch.inclusion(U,
      Packet.Unary{
        Structural.head_at(n,U,s,Interpret.incl_src_decl(n,m,c,Some{e},role)),
        Structural.head_at(n,U,s,Interpret.incl_dst_decl(n,m,c,Some{e},role)),
        Interpret.inclusion_edge(U,
          Structural.head_at(n,U,s,Interpret.incl_src_decl(n,m,c,Some{e},role)),
          Structural.head_at(n,U,s,Interpret.incl_dst_decl(n,m,c,Some{e},role)))}):
  match role:
    case Shared.Head{}:
      Interpret.inclusion_of_inherits(n,U,m,s,c,e,hsup,inherits,adm_live,adm_inj)
    case Shared.Source{lp,rq}:
      +habs_e: {Core.row_abstract(n,m,e) == True{} : Bool} =
        data_pair_fst({Core.row_abstract(n,m,e) == True{} : Bool},
          {Core.row_ref(n,m,c) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(n)>},
          Core.supported_super(n,m,sup,c,e,hsup))
      Index.absurd(
        Dispatch.inclusion(U,
          Packet.Unary{
            Structural.head_at(n,U,s,Interpret.incl_src_decl(n,m,c,Some{e},Shared.Source{lp,rq})),
            Structural.head_at(n,U,s,Interpret.incl_dst_decl(n,m,c,Some{e},Shared.Source{lp,rq})),
            Interpret.inclusion_edge(U,
              Structural.head_at(n,U,s,Interpret.incl_src_decl(n,m,c,Some{e},Shared.Source{lp,rq})),
              Structural.head_at(n,U,s,Interpret.incl_dst_decl(n,m,c,Some{e},Shared.Source{lp,rq})))}),
        LocalId.disabled_slot(
          FamilyRef.present(Index.At(n),Core.row_parent(n,m,e)),
          Equal.cong(Maybe<&2,Index.At(n)>,Bool,FamilyRef.present(Index.At(n)),
            Core.row_parent(n,m,e),None{},Core.supported_abstract_parent_none(n,m,sup,e,habs_e)),
          rq))
    case Shared.Target{lr,rs}:
      +habs_e: {Core.row_abstract(n,m,e) == True{} : Bool} =
        data_pair_fst({Core.row_abstract(n,m,e) == True{} : Bool},
          {Core.row_ref(n,m,c) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(n)>},
          Core.supported_super(n,m,sup,c,e,hsup))
      Index.absurd(
        Dispatch.inclusion(U,
          Packet.Unary{
            Structural.head_at(n,U,s,Interpret.incl_src_decl(n,m,c,Some{e},Shared.Target{lr,rs})),
            Structural.head_at(n,U,s,Interpret.incl_dst_decl(n,m,c,Some{e},Shared.Target{lr,rs})),
            Interpret.inclusion_edge(U,
              Structural.head_at(n,U,s,Interpret.incl_src_decl(n,m,c,Some{e},Shared.Target{lr,rs})),
              Structural.head_at(n,U,s,Interpret.incl_dst_decl(n,m,c,Some{e},Shared.Target{lr,rs})))}),
        LocalId.disabled_slot(
          ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,e))),
          Equal.cong(FamilyRef.Reference<Index.At(n)>,Bool,
            z => ShapeRoles.reference(FamilyRef.kind(Index.At(n),z)),
            Core.row_ref(n,m,e),FamilyRef.Basic{},Core.supported_abstract_ref_basic(n,m,sup,e,habs_e)),
          rs))

def local_inclusion_dispatch_opt(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +sup: Core.Supported<n,m>,
    adm_live: Structural.Admitted(n,U,s),
    adm_inj: Structural.Admitted(n,U,s),
    inherits: Structural.Inherits(n,U,m,s),
    +c: Index.At(n), +opt: Maybe<&2,Index.At(n)>,
    +hopt: {Core.row_super(n,m,c) == opt : Maybe<&2,Index.At(n)>},
    +slot: FamOcc.Selected(Index.At(n),Core.row_fn(n,m),c,opt)) ->
    Dispatch.inclusion(U,
      Packet.Unary{
        Structural.head_at(n,U,s,Interpret.incl_src_decl(n,m,c,opt,slot)),
        Structural.head_at(n,U,s,Interpret.incl_dst_decl(n,m,c,opt,slot)),
        Interpret.inclusion_edge(U,
          Structural.head_at(n,U,s,Interpret.incl_src_decl(n,m,c,opt,slot)),
          Structural.head_at(n,U,s,Interpret.incl_dst_decl(n,m,c,opt,slot)))}):
  match opt:
    case None{}:
      Index.absurd(
        Dispatch.inclusion(U,
          Packet.Unary{
            Structural.head_at(n,U,s,Interpret.incl_src_decl(n,m,c,None{},slot)),
            Structural.head_at(n,U,s,Interpret.incl_dst_decl(n,m,c,None{},slot)),
            Interpret.inclusion_edge(U,
              Structural.head_at(n,U,s,Interpret.incl_src_decl(n,m,c,None{},slot)),
              Structural.head_at(n,U,s,Interpret.incl_dst_decl(n,m,c,None{},slot)))}),
        slot)
    case Some{e}:
      local_inclusion_dispatch_some(n,U,m,s,sup,adm_live,adm_inj,inherits,c,e,hopt,slot)

def local_inclusion_dispatch(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +sup: Core.Supported<n,m>,
    adm_live: Structural.Admitted(n,U,s),
    adm_inj: Structural.Admitted(n,U,s),
    inherits: Structural.Inherits(n,U,m,s),
    +c: Index.At(n), +sbox: FamOcc.SelectedBox<Index.At(n),Core.row_fn(n,m),c>) ->
    Dispatch.inclusion(U,Interpret.inclusion_packet(n,U,m,s,c,sbox)):
  match sbox:
    case FamOcc.SelectedBox{slot}:
      local_inclusion_dispatch_opt(n,U,m,s,sup,adm_live,adm_inj,inherits,c,
        Core.row_super(n,m,c),{==},slot)

# Forward satisfaction of each LocalId on interpret_code (Bridge.lean: local_model).
def local_model_set_valued(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    adm4: Structural.Admitted(n,U,s),
    keys: Structural.Keys(n,U,m,s),
    +d: Index.At(n), +map: Family.MapBox<Index.At(n),Core.row_fn(n,m),d>,
    +ordinary: LocalId.OrdinaryAt(Index.At(n),Core.core_family(n,m),d,map)) ->
    Dispatch.set_valued(U,ordinary_packet(n,U,m,s,d,map)):
  match map:
    case Family.MapBox{Slots.HeadMap{p}}: Interpret.head_set_valued(n,U,m,s,d)
    case Family.MapBox{Slots.ParentMap{p}}: Interpret.parent_set_valued(n,U,m,s,d)
    case Family.MapBox{Slots.DereferenceMap{r}}: Interpret.deref_set_valued(n,U,m,s,d)
    case Family.MapBox{Slots.TargetMap{p,r}}:
      +hr: {ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))) == True{} : Bool} =
        LocalId.from_enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),r)
      +hk: {FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)) == Syntax.ReferenceSet{} : Syntax.DeclKind} =
        ordinary_ref_is_set(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)),hr,ordinary)
      Interpret.target_set_valued(n,U,m,s,d,hk,keys,adm4)

def local_model_multiplicity(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    typed1: Structural.Typed(n,U,m,s),
    typed2: Structural.Typed(n,U,m,s),
    typed3: Structural.Typed(n,U,m,s),
    adms: Structural.Copies(9n,Structural.Admitted(n,U,s)),
    parents: Structural.Parents(n,U,m,s),
    refs1: Structural.References(n,U,m,s),
    refs2: Structural.References(n,U,m,s),
    refs3: Structural.References(n,U,m,s),
    refs4: Structural.References(n,U,m,s),
    mults: Structural.Multiplicities(n,U,m,s),
    bch: Interpret.BatchContainsHeads(n,U,s),
    bdt1: Interpret.BatchDerefTargets(n,U,m,s),
    bdt2: Interpret.BatchDerefTargets(n,U,m,s),
    +d: Index.At(n), +map: Family.MapBox<Index.At(n),Core.row_fn(n,m),d>) ->
    Dispatch.target_multiplicity(U,
      LocalBank.map_range(Index.At(n),Core.row_fn(n,m),d,map),
      ordinary_packet(n,U,m,s,d,map)):
  match adms:
    case (a1,(a2,(a3,adms6))):
      match map:
        case Family.MapBox{Slots.HeadMap{p}}:
          +pos: Index.At(n) = Interpret.parent_or_self(n,m,d)
          +hp: {Core.row_parent(n,m,d) == Some{pos} : Maybe<&2,Index.At(n)>} =
            parent_present(n,m,d,LocalId.from_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),p))
          Interpret.head_multiplicity_of(n,U,m,s,bch,a1,a2,a3,d,pos,hp,mults)
        case Family.MapBox{Slots.ParentMap{p}}:
          +pos: Index.At(n) = Interpret.parent_or_self(n,m,d)
          +hp: {Core.row_parent(n,m,d) == Some{pos} : Maybe<&2,Index.At(n)>} =
            parent_present(n,m,d,LocalId.from_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),p))
          Interpret.parent_one_of(n,U,m,s,typed1,a1,a2,d,pos,hp,parents)
        case Family.MapBox{Slots.DereferenceMap{r}}:
          +tos: Index.At(n) = Interpret.target_or_self(n,m,d)
          +ht: {Core.row_target(n,m,d) == Some{tos} : Maybe<&2,Index.At(n)>} =
            target_present(n,m,d,LocalId.from_enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),r))
          Interpret.deref_one_of(n,U,m,s,typed1,a1,a2,d,tos,ht,refs1)
        case Family.MapBox{Slots.TargetMap{p,r}}:
          +pos: Index.At(n) = Interpret.parent_or_self(n,m,d)
          +tos: Index.At(n) = Interpret.target_or_self(n,m,d)
          +hp: {Core.row_parent(n,m,d) == Some{pos} : Maybe<&2,Index.At(n)>} =
            parent_present(n,m,d,LocalId.from_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),p))
          +ht: {Core.row_target(n,m,d) == Some{tos} : Maybe<&2,Index.At(n)>} =
            target_present(n,m,d,LocalId.from_enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),r))
          Interpret.composite_target_multiplicity(n,U,m,s,typed2,typed3,adms6,
            refs1,refs2,refs3,refs4,bdt1,bdt2,d,tos,ht,
            Interpret.head_multiplicity_of(n,U,m,s,bch,a1,a2,a3,d,pos,hp,mults))

def local_model_at(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +sup: Core.Supported<n,m>,
    typeds: Structural.Copies(3n,Structural.Typed(n,U,m,s)),
    adms: Structural.Copies(13n,Structural.Admitted(n,U,s)),
    loc1: LocalConditions(n,U,m,s),
    loc2: LocalConditions(n,U,m,s),
    loc3: LocalConditions(n,U,m,s),
    loc4: LocalConditions(n,U,m,s),
    bch: Interpret.BatchContainsHeads(n,U,s),
    bdt1: Interpret.BatchDerefTargets(n,U,m,s),
    bdt2: Interpret.BatchDerefTargets(n,U,m,s),
    +id: LocalId.LocalId<Index.At(n),Core.core_family(n,m)>) ->
    FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
      Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),
      Interpret.interpret_code(n,U,m,s),local_formula(n,m,id)):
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
                              Concrete.respects(U)(Builtin.SetValued{},
                                Packet.unary_code(U,ordinary_packet(n,U,m,s,d,map)),
                                Graph.compose(Arity.Unary,Unit,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
                                  Vertex.Code<U>,Arrow.Code<U>,
                                  SchemaArrow.set_valued(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,
                                    Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Builtins.code(),
                                    LocalBank.role_graph(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m)),
                                    FamOcc.Ordinary{d,map}),
                                  Interpret.interpret_code(n,U,m,s)),
                                ordinary_set_binding_same(n,U,m,s,d,map),
                                Concrete.introduce(U,Builtin.SetValued{},ordinary_packet(n,U,m,s,d,map),
                                  ordinary_packet_admitted(n,U,m,s,d,map,a1,a2,a3,a4),
                                  local_model_set_valued(n,U,m,s,a5,key1,d,map,ordinary)))
                            case LocalId.Multiplicity{d,map}:
                              +rng: Builtin.Range = LocalBank.map_range(Index.At(n),Core.row_fn(n,m),d,map)
                              Concrete.respects(U)(Builtin.TargetMultiplicity{rng},
                                Packet.unary_code(U,ordinary_packet(n,U,m,s,d,map)),
                                Graph.compose(Arity.Unary,Unit,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
                                  Vertex.Code<U>,Arrow.Code<U>,
                                  SchemaArrow.binding(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
                                    LocalBank.role_graph(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m)),
                                    FamOcc.Ordinary{d,map}),
                                  Interpret.interpret_code(n,U,m,s)),
                                ordinary_mult_binding_same(n,U,m,s,d,map),
                                Concrete.introduce(U,Builtin.TargetMultiplicity{rng},ordinary_packet(n,U,m,s,d,map),
                                  ordinary_packet_admitted(n,U,m,s,d,map,a1,a2,a3,a4),
                                  local_model_multiplicity(n,U,m,s,t1,t2,t3,
                                    (a5,(a6,(a7,(a8,(a9,(a10,(a11,(a12,(a13,Unit{}))))))))),
                                    par1,ref1,ref2,ref3,ref4,mul1,bch,bdt1,bdt2,d,map)))
                            case LocalId.Inclusion{c,FamOcc.SelectedBox{slot}}:
                              +src_d: Index.At(n) = Interpret.incl_src_decl(n,m,c,Core.row_super(n,m,c),slot)
                              +dst_d: Index.At(n) = Interpret.incl_dst_decl(n,m,c,Core.row_super(n,m,c),slot)
                              Concrete.respects(U)(Builtin.Inclusion{},
                                Packet.unary_code(U,Interpret.inclusion_packet(n,U,m,s,c,FamOcc.SelectedBox{slot})),
                                Graph.compose(Arity.Unary,Unit,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
                                  Vertex.Code<U>,Arrow.Code<U>,
                                  SchemaArrow.inclusion(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,
                                    Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Builtins.code(),
                                    LocalBank.role_graph(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m)),
                                    FamOcc.Inclusion{c,FamOcc.SelectedBox{slot}}),
                                  Interpret.interpret_code(n,U,m,s)),
                                inclusion_binding_same(n,U,m,s,c,FamOcc.SelectedBox{slot}),
                                Concrete.introduce(U,Builtin.Inclusion{},
                                  Interpret.inclusion_packet(n,U,m,s,c,FamOcc.SelectedBox{slot}),
                                  unary_packet_admitted(U,
                                    Structural.head_at(n,U,s,src_d),
                                    Structural.head_at(n,U,s,dst_d),
                                    Interpret.inclusion_edge(U,Structural.head_at(n,U,s,src_d),Structural.head_at(n,U,s,dst_d)),
                                    a1(src_d),a2(dst_d),
                                    Interpret.inclusion_arrow_valid(n,U,m,s,c,FamOcc.SelectedBox{slot},a3,a4)),
                                  local_inclusion_dispatch(n,U,m,s,sup,a5,a6,inh1,c,FamOcc.SelectedBox{slot})))
                            case LocalId.Inverse{d,hp}:
                              +pos: Index.At(n) = Interpret.parent_or_self(n,m,d)
                              Concrete.respects(U)(Builtin.Inverse{},
                                Packet.opposite_code(U,Interpret.inverse_packet(n,U,m,s,d)),
                                Graph.compose(Arity.Opposite,Bool,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
                                  Vertex.Code<U>,Arrow.Code<U>,
                                  Graph.compose(Arity.Opposite,Bool,
                                    Family.ClassBox<Index.At(n),Core.row_fn(n,m),d>,
                                    Family.MapBox<Index.At(n),Core.row_fn(n,m),d>,
                                    Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
                                    LocalBank.inverse_local(Index.At(n),Core.row_fn(n,m),d,hp),
                                    LocalBank.role_binding(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),d)),
                                  Interpret.interpret_code(n,U,m,s)),
                                inverse_binding_same(n,U,m,s,d,hp),
                                Concrete.introduce(U,Builtin.Inverse{},Interpret.inverse_packet(n,U,m,s,d),
                                  opposite_packet_admitted(U,
                                    Structural.head_at(n,U,s,pos),Structural.head_at(n,U,s,d),
                                    Interpret.head_edge(n,U,m,s,d),Interpret.parent_edge(n,U,m,s,d),
                                    a1(pos),a2(d),
                                    Interpret.head_arrow_valid(n,U,m,s,d,a3(pos),a4(d)),
                                    Interpret.parent_arrow_valid(n,U,m,s,d,a5(d),a6(pos))),
                                  Interpret.parent_inverse(n,U,m,s,d)))
                            case LocalId.Commutation{d,hp,hr}:
                              +pos: Index.At(n) = Interpret.parent_or_self(n,m,d)
                              +tos: Index.At(n) = Interpret.target_or_self(n,m,d)
                              Concrete.respects(U)(Builtin.Commutation{},
                                Packet.triangle_code(U,Interpret.triangle_packet(n,U,m,s,d)),
                                Graph.compose(Arity.Triangle,Arity.TriangleEdge,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
                                  Vertex.Code<U>,Arrow.Code<U>,
                                  Graph.compose(Arity.Triangle,Arity.TriangleEdge,
                                    Family.ClassBox<Index.At(n),Core.row_fn(n,m),d>,
                                    Family.MapBox<Index.At(n),Core.row_fn(n,m),d>,
                                    Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
                                    LocalBank.triangle_local(Index.At(n),Core.row_fn(n,m),d,hp,hr),
                                    LocalBank.role_binding(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),d)),
                                  Interpret.interpret_code(n,U,m,s)),
                                triangle_binding_same(n,U,m,s,d,hp,hr),
                                Concrete.introduce(U,Builtin.Commutation{},Interpret.triangle_packet(n,U,m,s,d),
                                  triangle_packet_admitted(U,
                                    Structural.head_at(n,U,s,pos),
                                    Structural.head_at(n,U,s,d),
                                    Structural.head_at(n,U,s,tos),
                                    Interpret.head_edge(n,U,m,s,d),
                                    Interpret.deref_edge(n,U,m,s,d),
                                    Interpret.target_edge(n,U,m,s,d),
                                    a1(pos),a2(d),a3(tos),
                                    Interpret.head_arrow_valid(n,U,m,s,d,a4(pos),a5(d)),
                                    Interpret.deref_arrow_valid(n,U,m,s,d,a6(d),a7(tos)),
                                    Interpret.target_arrow_valid(n,U,m,s,d,a8(pos),a9(tos))),
                                  Interpret.target_commutes(n,U,m,s,d)))
                            case LocalId.LiteralKey{d,hk,hp}:
                              +pos: Index.At(n) = Interpret.parent_or_self(n,m,d)
                              +tos: Index.At(n) = Interpret.target_or_self(n,m,d)
                              +hp_some: {Core.row_parent(n,m,d) == Some{pos} : Maybe<&2,Index.At(n)>} =
                                parent_present(n,m,d,hp)
                              +ht_some: {Core.row_target(n,m,d) == Some{tos} : Maybe<&2,Index.At(n)>} =
                                target_present(n,m,d,set_kind_is_reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)),hk))
                              Concrete.respects(U)(Builtin.KeyFamily{2n},
                                Packet.fan_out_code(U,2n,Interpret.key_packet(n,U,m,s,d)),
                                Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
                                  Vertex.Code<U>,Arrow.Code<U>,
                                  Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),
                                    Family.ClassBox<Index.At(n),Core.row_fn(n,m),d>,
                                    Family.MapBox<Index.At(n),Core.row_fn(n,m),d>,
                                    Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
                                    LocalBank.key_local(Index.At(n),Core.row_fn(n,m),d,hk,hp),
                                    LocalBank.role_binding(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),d)),
                                  Interpret.interpret_code(n,U,m,s)),
                                key_binding_same(n,U,m,s,d,hk,hp),
                                Concrete.introduce(U,Builtin.KeyFamily{2n},Interpret.key_packet(n,U,m,s,d),
                                  key_packet_admitted(n,U,m,s,d,a1,a2,a3),
                                  Interpret.key_local_of_keys(n,U,m,s,t1,(a4,(a5,(a6,(a7,(a8,Unit{}))))),
                                    par1,ref1,key1,d,pos,tos,hk,hp_some,ht_some)))

# [proof->req~clafer-structural-satisfaction~1]
def local_model(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +sup: Core.Supported<n,m>,
    typeds: Structural.Copies(3n,Structural.Typed(n,U,m,s)),
    adms: Structural.Copies(13n,Structural.Admitted(n,U,s)),
    locs: Structural.Copies(4n,LocalConditions(n,U,m,s)),
    bch: Interpret.BatchContainsHeads(n,U,s),
    bdt1: Interpret.BatchDerefTargets(n,U,m,s),
    bdt2: Interpret.BatchDerefTargets(n,U,m,s)) ->
    LocalIsModel(n,U,m,Interpret.interpret_code(n,U,m,s)):
  match locs:
    case (l1,(l2,(l3,(l4,lr)))):
      local_is_model_of_ids(n,U,m,Interpret.interpret_code(n,U,m,s),
        id => local_model_at(n,U,m,s,sup,typeds,adms,l1,l2,l3,l4,bch,bdt1,bdt2,id))

# Backward reflection from LocalIsModel on interpret_code to LocalConditions (Bridge.lean: local_model_iff).
def backward_parents(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    typed1: Structural.Typed(n,U,m,s),
    typed2: Structural.Typed(n,U,m,s),
    model: LocalIsModel(n,U,m,Interpret.interpret_code(n,U,m,s))) ->
    Structural.Parents(n,U,m,s):
  d => p => hp_in => xu => hx =>
    +hp: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>} = hp_in
    +hpres: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool} =
      parent_some_present(n,Core.row_parent(n,m,d),p,hp)
    +map: Family.MapBox<Index.At(n),Core.row_fn(n,m),d> =
      Family.MapBox{Slots.ParentMap{LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hpres)}}
    Interpret.parent_one_to(n,U,m,s,typed1,typed2,d,p,hp,
      reflect_target_mult(U,Defaults.one(),
        Graph.compose(Arity.Unary,Unit,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
          Vertex.Code<U>,Arrow.Code<U>,
          SchemaArrow.binding(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
            LocalBank.role_graph(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m)),
            FamOcc.Ordinary{d,map}),
          Interpret.interpret_code(n,U,m,s)),
        Interpret.parent_arrow(n,U,m,s,d),
        {==},
        local_holds_at(n,U,m,Interpret.interpret_code(n,U,m,s),model,LocalId.Multiplicity{d,map})),
      xu,hx)

def backward_references(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    typed1: Structural.Typed(n,U,m,s),
    typed2: Structural.Typed(n,U,m,s),
    model: LocalIsModel(n,U,m,Interpret.interpret_code(n,U,m,s))) ->
    Structural.References(n,U,m,s):
  d => t => ht_in => xu => hx =>
    +ht: {Core.row_target(n,m,d) == Some{t} : Maybe<&2,Index.At(n)>} = ht_in
    +href: {ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))) == True{} : Bool} =
      ref_target_some_reference(n,Core.row_ref(n,m,d),t,ht)
    +map: Family.MapBox<Index.At(n),Core.row_fn(n,m),d> =
      Family.MapBox{Slots.DereferenceMap{LocalId.to_enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))),href)}}
    Interpret.deref_one_to(n,U,m,s,typed1,typed2,d,t,ht,
      reflect_target_mult(U,Defaults.one(),
        Graph.compose(Arity.Unary,Unit,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
          Vertex.Code<U>,Arrow.Code<U>,
          SchemaArrow.binding(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
            LocalBank.role_graph(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m)),
            FamOcc.Ordinary{d,map}),
          Interpret.interpret_code(n,U,m,s)),
        Interpret.deref_arrow(n,U,m,s,d),
        {==},
        local_holds_at(n,U,m,Interpret.interpret_code(n,U,m,s),model,LocalId.Multiplicity{d,map})),
      xu,hx)

def none_some_empty(-A: Data, -x: A, h: {None{} == Some{x} : Maybe<&2,A>}) -> Empty:
  Logic.false_true(Equal.cong(Maybe<&2,A>,Bool,FamilyRef.present(A),None{},Some{x},h))

def make_head_selected_opt(+n: Nat, +m: Core.Core<n>, +d: Index.At(n), +e: Index.At(n),
    +opt: Maybe<&2,Index.At(n)>,
    heq: {opt == Some{e} : Maybe<&2,Index.At(n)>}) ->
    FamOcc.Selected(Index.At(n),Core.row_fn(n,m),d,opt):
  match opt:
    case None{}:
      none_some_empty(Index.At(n),e,heq)
    case Some{e2}:
      Shared.Head{}

def incl_head_src_opt(+n: Nat, +m: Core.Core<n>, +d: Index.At(n), +e: Index.At(n),
    +opt: Maybe<&2,Index.At(n)>,
    +heq: {opt == Some{e} : Maybe<&2,Index.At(n)>}) ->
    {Interpret.incl_src_decl(n,m,d,opt,make_head_selected_opt(n,m,d,e,opt,heq)) == d : Index.At(n)}:
  match opt:
    case None{}:
      Index.absurd({Interpret.incl_src_decl(n,m,d,None{},none_some_empty(Index.At(n),e,heq)) == d : Index.At(n)},
        none_some_empty(Index.At(n),e,heq))
    case Some{e2}:
      {==}

def incl_head_dst_opt(+n: Nat, +m: Core.Core<n>, +d: Index.At(n), +e: Index.At(n),
    +opt: Maybe<&2,Index.At(n)>,
    +heq: {opt == Some{e} : Maybe<&2,Index.At(n)>}) ->
    {Interpret.incl_dst_decl(n,m,d,opt,make_head_selected_opt(n,m,d,e,opt,heq)) == e : Index.At(n)}:
  match opt:
    case None{}:
      Index.absurd({Interpret.incl_dst_decl(n,m,d,None{},none_some_empty(Index.At(n),e,heq)) == e : Index.At(n)},
        none_some_empty(Index.At(n),e,heq))
    case Some{e2}:
      Equal.cong(Maybe<&2,Index.At(n)>,Index.At(n),o => FamilyRef.get(Index.At(n),o,e),
        Some{e2},Some{e},heq)

def bh_holds_slot(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +slot: FamOcc.Selected(Index.At(n),Core.row_fn(n,m),d,Core.row_super(n,m,d)),
    model: LocalIsModel(n,U,m,Interpret.interpret_code(n,U,m,s))) ->
    FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
      Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),
      Interpret.interpret_code(n,U,m,s),local_formula(n,m,LocalId.Inclusion{d,FamOcc.SelectedBox{slot}})):
  local_holds_at(n,U,m,Interpret.interpret_code(n,U,m,s),model,LocalId.Inclusion{d,FamOcc.SelectedBox{slot}})

def bh_reflect_slot(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +slot: FamOcc.Selected(Index.At(n),Core.row_fn(n,m),d,Core.row_super(n,m,d)),
    holds: FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
      Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),
      Interpret.interpret_code(n,U,m,s),local_formula(n,m,LocalId.Inclusion{d,FamOcc.SelectedBox{slot}}))) ->
    ArrowInclusion(U,Interpret.inclusion_arrow(n,U,m,s,d,FamOcc.SelectedBox{slot})):
  reflect_inclusion(U,
    Graph.compose(Arity.Unary,Unit,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      Vertex.Code<U>,Arrow.Code<U>,
      SchemaArrow.inclusion(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,
        Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Builtins.code(),
        LocalBank.role_graph(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m)),
        FamOcc.Inclusion{d,FamOcc.SelectedBox{slot}}),
      Interpret.interpret_code(n,U,m,s)),
    Interpret.inclusion_arrow(n,U,m,s,d,FamOcc.SelectedBox{slot}),
    {==},
    holds)

def bh_finish_slot(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +slot: FamOcc.Selected(Index.At(n),Core.row_fn(n,m),d,Core.row_super(n,m,d)),
    holds: FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
      Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
      Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),
      Interpret.interpret_code(n,U,m,s),local_formula(n,m,LocalId.Inclusion{d,FamOcc.SelectedBox{slot}})),
    +xu: U,
    hx_src: Structural.InHead(n,U,s,Interpret.incl_src_decl(n,m,d,Core.row_super(n,m,d),slot),xu)) ->
    Structural.InHead(n,U,s,Interpret.incl_dst_decl(n,m,d,Core.row_super(n,m,d),slot),xu):
  Interpret.inclusion_to_inherits(n,U,s,
    Interpret.incl_src_decl(n,m,d,Core.row_super(n,m,d),slot),
    Interpret.incl_dst_decl(n,m,d,Core.row_super(n,m,d),slot),
    bh_reflect_slot(n,U,m,s,d,slot,holds),xu,hx_src)

def backward_inherits_some(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), +e: Index.At(n),
    +hsup: {Core.row_super(n,m,d) == Some{e} : Maybe<&2,Index.At(n)>},
    model: LocalIsModel(n,U,m,Interpret.interpret_code(n,U,m,s)),
    +xu: U, hx: Structural.InHead(n,U,s,d,xu)) ->
    Structural.InHead(n,U,s,e,xu):
  +slot: FamOcc.Selected(Index.At(n),Core.row_fn(n,m),d,Core.row_super(n,m,d)) =
    make_head_selected_opt(n,m,d,e,Core.row_super(n,m,d),hsup)
  +src_d: Index.At(n) = Interpret.incl_src_decl(n,m,d,Core.row_super(n,m,d),slot)
  +dst_d: Index.At(n) = Interpret.incl_dst_decl(n,m,d,Core.row_super(n,m,d),slot)
  +esrc: {src_d == d : Index.At(n)} =
    incl_head_src_opt(n,m,d,e,Core.row_super(n,m,d),hsup)
  +edst: {dst_d == e : Index.At(n)} =
    incl_head_dst_opt(n,m,d,e,Core.row_super(n,m,d),hsup)
  Interpret.cast_in_head(n,U,s,dst_d,e,xu,edst,
    bh_finish_slot(n,U,m,s,d,slot,bh_holds_slot(n,U,m,s,d,slot,model),xu,
      Interpret.cast_in_head(n,U,s,d,src_d,xu,Equal.sym(Index.At(n),src_d,d,esrc),hx)))

def backward_inherits(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    model: LocalIsModel(n,U,m,Interpret.interpret_code(n,U,m,s))) ->
    Structural.Inherits(n,U,m,s):
  d => e => he => xu => hx =>
    backward_inherits_some(n,U,m,s,d,e,he,model,xu,hx)

def backward_keys(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +wf: Core.WellFormed<n,m>, +sup: Core.Supported<n,m>,
    typed: Structural.Typed(n,U,m,s),
    ps: Structural.Copies(6n,Structural.Parents(n,U,m,s)),
    rs: Structural.Copies(6n,Structural.References(n,U,m,s)),
    adms: Structural.Copies(6n,Structural.Admitted(n,U,s)),
    model: LocalIsModel(n,U,m,Interpret.interpret_code(n,U,m,s))) ->
    Structural.Keys(n,U,m,s):
  d => hk_in => xu => yu => ant =>
    +hk: {FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)) == Syntax.ReferenceSet{} : Syntax.DeclKind} = hk_in
    +href: {ShapeRoles.reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d))) == True{} : Bool} =
      set_kind_is_reference(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)),hk)
    +hpres: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool} =
      reference_has_parent(n,m,wf,sup,d,href)
    +pos: Index.At(n) = Interpret.parent_or_self(n,m,d)
    +tos: Index.At(n) = Interpret.target_or_self(n,m,d)
    +hp_some: {Core.row_parent(n,m,d) == Some{pos} : Maybe<&2,Index.At(n)>} =
      parent_present(n,m,d,hpres)
    +ht_some: {Core.row_target(n,m,d) == Some{tos} : Maybe<&2,Index.At(n)>} =
      target_present(n,m,d,href)
    Interpret.key_local_to_keys(n,U,m,s,typed,ps,rs,adms,d,pos,tos,hp_some,ht_some,
      KeyReflection.reflect(U,2n,Interpret.key_packet(n,U,m,s,d),
        Concrete.respects(U)(Builtin.KeyFamily{2n},
          Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
            Vertex.Code<U>,Arrow.Code<U>,
            Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),
              Family.ClassBox<Index.At(n),Core.row_fn(n,m),d>,
              Family.MapBox<Index.At(n),Core.row_fn(n,m),d>,
              Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
              LocalBank.key_local(Index.At(n),Core.row_fn(n,m),d,hk,hpres),
              LocalBank.role_binding(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),d)),
            Interpret.interpret_code(n,U,m,s)),
          Packet.fan_out_code(U,2n,Interpret.key_packet(n,U,m,s,d)),
          Graph.sym(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<U>,Arrow.Code<U>,
            Packet.fan_out_code(U,2n,Interpret.key_packet(n,U,m,s,d)),
            Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
              Vertex.Code<U>,Arrow.Code<U>,
              Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),
                Family.ClassBox<Index.At(n),Core.row_fn(n,m),d>,
                Family.MapBox<Index.At(n),Core.row_fn(n,m),d>,
                Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
                LocalBank.key_local(Index.At(n),Core.row_fn(n,m),d,hk,hpres),
                LocalBank.role_binding(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m),d)),
              Interpret.interpret_code(n,U,m,s)),
            key_binding_same(n,U,m,s,d,hk,hpres)),
          local_holds_at(n,U,m,Interpret.interpret_code(n,U,m,s),model,LocalId.LiteralKey{d,hk,hpres}))),
      xu,yu,ant)

def backward_multiplicities(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    adm1: Structural.Admitted(n,U,s),
    adm2: Structural.Admitted(n,U,s),
    bch: Interpret.BatchContainsHeads(n,U,s),
    model: LocalIsModel(n,U,m,Interpret.interpret_code(n,U,m,s))) ->
    Structural.Multiplicities(n,U,m,s):
  d => p => hp_in => pu => hp_mem =>
    +hp: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>} = hp_in
    +hpres: {FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)) == True{} : Bool} =
      parent_some_present(n,Core.row_parent(n,m,d),p,hp)
    +map: Family.MapBox<Index.At(n),Core.row_fn(n,m),d> =
      Family.MapBox{Slots.HeadMap{LocalId.to_enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,d)),hpres)}}
    Interpret.head_multiplicity_to(n,U,m,s,bch,adm1,adm2,d,p,hp,
      reflect_target_mult(U,Core.row_mult(n,m,d),
        Graph.compose(Arity.Unary,Unit,Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
          Vertex.Code<U>,Arrow.Code<U>,
          SchemaArrow.binding(Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
            LocalBank.role_graph(Index.At(n),Core.core_root(n,m),Core.row_fn(n,m)),
            FamOcc.Ordinary{d,map}),
          Interpret.interpret_code(n,U,m,s)),
        Interpret.head_arrow(n,U,m,s,d),
        {==},
        local_holds_at(n,U,m,Interpret.interpret_code(n,U,m,s),model,LocalId.Multiplicity{d,map})),
      pu,hp_mem)

def build_parents_6(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    ts: Structural.Copies(12n,Structural.Typed(n,U,m,s)),
    ms: Structural.Copies(6n,LocalIsModel(n,U,m,Interpret.interpret_code(n,U,m,s)))) ->
    Structural.Copies(6n,Structural.Parents(n,U,m,s)):
  match ts:
    case (t1,(t2,(t3,(t4,(t5,(t6,(t7,(t8,(t9,(t10,(t11,(t12,tr)))))))))))):
      match ms:
        case (m1,(m2,(m3,(m4,(m5,(m6,mr)))))):
          (backward_parents(n,U,m,s,t1,t2,m1),
           (backward_parents(n,U,m,s,t3,t4,m2),
            (backward_parents(n,U,m,s,t5,t6,m3),
             (backward_parents(n,U,m,s,t7,t8,m4),
              (backward_parents(n,U,m,s,t9,t10,m5),
               (backward_parents(n,U,m,s,t11,t12,m6),Unit{}))))))

def build_refs_6(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    ts: Structural.Copies(12n,Structural.Typed(n,U,m,s)),
    ms: Structural.Copies(6n,LocalIsModel(n,U,m,Interpret.interpret_code(n,U,m,s)))) ->
    Structural.Copies(6n,Structural.References(n,U,m,s)):
  match ts:
    case (t1,(t2,(t3,(t4,(t5,(t6,(t7,(t8,(t9,(t10,(t11,(t12,tr)))))))))))):
      match ms:
        case (m1,(m2,(m3,(m4,(m5,(m6,mr)))))):
          (backward_references(n,U,m,s,t1,t2,m1),
           (backward_references(n,U,m,s,t3,t4,m2),
            (backward_references(n,U,m,s,t5,t6,m3),
             (backward_references(n,U,m,s,t7,t8,m4),
              (backward_references(n,U,m,s,t9,t10,m5),
               (backward_references(n,U,m,s,t11,t12,m6),Unit{}))))))

# [proof->req~clafer-structural-satisfaction~1]
def local_model_backward(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +wf: Core.WellFormed<n,m>, +sup: Core.Supported<n,m>,
    typeds_main: Structural.Copies(5n,Structural.Typed(n,U,m,s)),
    typeds_p: Structural.Copies(12n,Structural.Typed(n,U,m,s)),
    typeds_r: Structural.Copies(12n,Structural.Typed(n,U,m,s)),
    adms: Structural.Copies(8n,Structural.Admitted(n,U,s)),
    bch: Interpret.BatchContainsHeads(n,U,s),
    models_main: Structural.Copies(5n,LocalIsModel(n,U,m,Interpret.interpret_code(n,U,m,s))),
    models_p: Structural.Copies(6n,LocalIsModel(n,U,m,Interpret.interpret_code(n,U,m,s))),
    models_r: Structural.Copies(6n,LocalIsModel(n,U,m,Interpret.interpret_code(n,U,m,s)))) ->
    LocalConditions(n,U,m,s):
  match typeds_main:
    case (t1,(t2,(t3,(t4,(t5,tr))))):
      match adms:
        case (a1,(a2,adms6)):
          match models_main:
            case (m_inh,(m_par,(m_ref,(m_key,(m_mul,mr))))):
              (backward_inherits(n,U,m,s,m_inh),
               (backward_parents(n,U,m,s,t1,t2,m_par),
                (backward_references(n,U,m,s,t3,t4,m_ref),
                 (backward_keys(n,U,m,s,wf,sup,t5,
                    build_parents_6(n,U,m,s,typeds_p,models_p),
                    build_refs_6(n,U,m,s,typeds_r,models_r),
                    adms6,m_key),
                  backward_multiplicities(n,U,m,s,a1,a2,bch,m_mul)))))

def split_typed(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    sat: Structural.StructuralSatisfies<n,U,m,s>) -> Structural.Typed(n,U,m,s):
  match sat:
    case Structural.StructuralSatisfies{typed,rooted,inh,abs,pars,refs,keys,mults,grps,dd}: typed

def split_global(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    sat: Structural.StructuralSatisfies<n,U,m,s>) -> GlobalConditions(n,U,m,s):
  match sat:
    case Structural.StructuralSatisfies{typed,rooted,inh,abs,pars,refs,keys,mults,grps,dd}:
      (rooted,(abs,(grps,dd)))

def split_local(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    sat: Structural.StructuralSatisfies<n,U,m,s>) -> LocalConditions(n,U,m,s):
  match sat:
    case Structural.StructuralSatisfies{typed,rooted,inh,abs,pars,refs,keys,mults,grps,dd}:
      (inh,(pars,(refs,(keys,mults))))

# [proof->req~clafer-structural-satisfaction~1]
def structural_model_to(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +sup: Core.Supported<n,m>,
    adms: Structural.Copies(13n,Structural.Admitted(n,U,s)),
    bch: Interpret.BatchContainsHeads(n,U,s),
    bdt1: Interpret.BatchDerefTargets(n,U,m,s),
    bdt2: Interpret.BatchDerefTargets(n,U,m,s),
    sats: Structural.Copies(7n,Structural.StructuralSatisfies<n,U,m,s>)) ->
    (Structural.Typed(n,U,m,s) &
     (GlobalConditions(n,U,m,s) &
      LocalIsModel(n,U,m,Interpret.interpret_code(n,U,m,s)))):
  match sats:
    case (Structural.StructuralSatisfies{typed0,rooted0,inh0,abs0,pars0,refs0,keys0,mults0,grps0,dd0},(s1,(s2,(s3,(s4,(s5,(s6,sr))))))):
      (typed0,
       ((rooted0,(abs0,(grps0,dd0))),
        local_model(n,U,m,s,sup,
          (split_typed(n,U,m,s,s1),(split_typed(n,U,m,s,s2),(split_typed(n,U,m,s,s3),Unit{}))),
          adms,
          ((inh0,(pars0,(refs0,(keys0,mults0)))),
           (split_local(n,U,m,s,s4),
            (split_local(n,U,m,s,s5),
             (split_local(n,U,m,s,s6),Unit{})))),
          bch,bdt1,bdt2)))

# [proof->req~clafer-structural-satisfaction~1]
def structural_model_of(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +wf: Core.WellFormed<n,m>, +sup: Core.Supported<n,m>,
    typed: Structural.Typed(n,U,m,s),
    glob: GlobalConditions(n,U,m,s),
    typeds_main: Structural.Copies(5n,Structural.Typed(n,U,m,s)),
    typeds_p: Structural.Copies(12n,Structural.Typed(n,U,m,s)),
    typeds_r: Structural.Copies(12n,Structural.Typed(n,U,m,s)),
    adms: Structural.Copies(8n,Structural.Admitted(n,U,s)),
    bch: Interpret.BatchContainsHeads(n,U,s),
    models_main: Structural.Copies(5n,LocalIsModel(n,U,m,Interpret.interpret_code(n,U,m,s))),
    models_p: Structural.Copies(6n,LocalIsModel(n,U,m,Interpret.interpret_code(n,U,m,s))),
    models_r: Structural.Copies(6n,LocalIsModel(n,U,m,Interpret.interpret_code(n,U,m,s)))) ->
    Structural.StructuralSatisfies<n,U,m,s>:
  structural_split_of(n,U,m,s,typed,glob,
    local_model_backward(n,U,m,s,wf,sup,typeds_main,typeds_p,typeds_r,adms,bch,models_main,models_p,models_r))

# ============================================================================
# Section 3: ConstraintFree AST, Disjoint Extension & Erasure Correspondence
# ============================================================================

def list_is_empty(-A: Data, xs: List<&2,A>) -> Bool:
  match xs:
    case []: True{}
    case x <> rest: False{}

def entry_constraint_free(entry: Traversal.Located) -> Bool:
  list_is_empty(Context.Constraint,Syntax.constraints(Traversal.declaration(entry)))

def entries_constraint_free(xs: List<&2,Traversal.Located>) -> Bool:
  match xs:
    case []: True{}
    case x <> rest: Bool.and(entry_constraint_free(x),entries_constraint_free(rest))

def is_constraint_free(ast: Traversal.AST) -> Bool:
  entries_constraint_free(Traversal.ast_entries(ast))

def ConstraintFree(+ast: Traversal.AST) -> Data:
  {is_constraint_free(ast) == True{} : Bool}

def empty_list_index_absurd(-A: Data, +xs: List<&2,A>,
    hemp: {list_is_empty(A,xs) == True{} : Bool},
    idx: Index.At(List.length(&2,A,xs))) -> Empty:
  match xs:
    case []: idx
    case x <> rest: Logic.false_true(hemp)

def entries_cf_at(+xs: List<&2,Traversal.Located>,
    hcf: {entries_constraint_free(xs) == True{} : Bool},
    +c: Index.At(List.length(&2,Traversal.Located,xs)),
    idx: Index.At(List.length(&2,Context.Constraint,
      Syntax.constraints(Traversal.declaration(Lists.get(Traversal.Located,xs,c)))))) -> Empty:
  match xs:
    case []: Index.absurd(Empty,c)
    case x <> rest:
      match c:
        case Index.ZeroIndex{}:
          empty_list_index_absurd(Context.Constraint,Syntax.constraints(Traversal.declaration(x)),
            Lookup.and_left(entry_constraint_free(x),entries_constraint_free(rest),hcf),idx)
        case Index.NextIndex{j}:
          entries_cf_at(rest,Lookup.and_right(entry_constraint_free(x),entries_constraint_free(rest),hcf),j,idx)

def constraint_id_empty(+ast: Traversal.AST, +h: ConstraintFree(ast),
    +q: CompileInput.ConstraintId<ast>) -> Empty:
  match q:
    case CompileInput.ConstraintId{owner,idx}:
      entries_cf_at(Traversal.ast_entries(ast),h,owner,idx)

def extra_empty_meaning(+ast: Traversal.AST, +attachments: CompileInput.Attachments(ast),
    q: CompileInput.ConstraintId<ast>,
    b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
      Vertex.Code<Unit>,Arrow.Code<Unit>>) -> Type:
  Empty

def structural_extra_meaning(+ast: Traversal.AST, +attachments: CompileInput.Attachments(ast), -U: Data,
    q: CompileInput.ConstraintId<ast>,
    b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
      Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  Empty

def structural_meaning(+ast: Traversal.AST, +attachments: CompileInput.Attachments(ast), -U: Data) ->
    (@p: Compile.Symbols(ast) ->
      Graph.Code<Compile.VocabVertices(ast,attachments)(p),Compile.VocabEdges(ast,attachments)(p),
        Vertex.Code<U>,Arrow.Code<U>> -> Type):
  Extension.meaning(CompileInput.ConstraintId<ast>,
    Compile.extra_vertices(ast,attachments),
    Compile.extra_edges(ast,attachments),
    Vertex.Code<U>,Arrow.Code<U>,
    Concrete.Meaning(U),
    structural_extra_meaning(ast,attachments,U))

def structural_extra_respects(+ast: Traversal.AST, +attachments: CompileInput.Attachments(ast),
    +h: ConstraintFree(ast), -U: Data) ->
    Diagram.Extensional(CompileInput.ConstraintId<ast>,
      Compile.extra_vertices(ast,attachments),
      Compile.extra_edges(ast,attachments),
      Vertex.Code<U>,Arrow.Code<U>,
      structural_extra_meaning(ast,attachments,U)):
  q => b => c => same => sat =>
    Index.absurd(Empty,constraint_id_empty(ast,h,q))

# [impl->req~clafer-structural-satisfaction~1]
def structural_interpretation(+ast: Traversal.AST, +attachments: CompileInput.Attachments(ast),
    +h: ConstraintFree(ast), -U: Data) ->
    Semantics.Interpretation<Compile.Symbols(ast),
      Compile.VocabVertices(ast,attachments),
      Compile.VocabEdges(ast,attachments),
      Vertex.Code<U>,Arrow.Code<U>>:
  Extension.interpretation(CompileInput.ConstraintId<ast>,
    Compile.extra_vertices(ast,attachments),
    Compile.extra_edges(ast,attachments),
    Vertex.Code<U>,Arrow.Code<U>,
    Binding.shape(U),Binding.shape_valid(U),
    Concrete.Meaning(U),
    structural_extra_meaning(ast,attachments,U),
    Concrete.respects(U),
    structural_extra_respects(ast,attachments,h,U))

def ast_row_fn(+ast: Traversal.AST) -> (Occurrence.At(ast) -> Family.Row<Occurrence.At(ast)>):
  c => CompileFamily.row_at(ast,c)

# Bridging Family.MapBox / FamOcc.SelectedBox / FamOcc.MapId / LocalId across Core.erase_row_eq.
def map_slot_cast(-C: Data, -row1: Family.Row<C>, -row2: Family.Row<C>,
    er: {row1 == row2 : Family.Row<C>},
    slot: Slots.MapSlots<
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,row1))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,row1))))>) ->
    Slots.MapSlots<
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,row2))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,row2))))>:
  %er : Slots.MapSlots<
    Slots.Enabled(FamilyRef.present(C,Family.parent(C,_))),
    Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,_))))>
  slot

def ast_to_core_mapbox(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +c: Occurrence.At(ast),
    map: Family.MapBox<Occurrence.At(ast),ast_row_fn(ast),c>) ->
    Family.MapBox<Occurrence.At(ast),Core.row_fn(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c>:
  match map:
    case Family.MapBox{slot}:
      Family.MapBox{map_slot_cast(Occurrence.At(ast),
        CompileFamily.row_at(ast,c),
        Core.row_at(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),
        Equal.sym(Family.Row<Occurrence.At(ast)>,
          Core.row_at(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),
          CompileFamily.row_at(ast,c),
          Core.erase_row_eq(ast,root_fallback,c)),
        slot)}

def core_to_ast_mapbox(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +c: Occurrence.At(ast),
    map: Family.MapBox<Occurrence.At(ast),Core.row_fn(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c>) ->
    Family.MapBox<Occurrence.At(ast),ast_row_fn(ast),c>:
  match map:
    case Family.MapBox{slot}:
      Family.MapBox{map_slot_cast(Occurrence.At(ast),
        Core.row_at(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),
        CompileFamily.row_at(ast,c),
        Core.erase_row_eq(ast,root_fallback,c),
        slot)}

def shared_class_cast(-C: Data, -rc1: Family.Row<C>, -rc2: Family.Row<C>,
    -rs1: Family.Row<C>, -rs2: Family.Row<C>,
    ec: {rc1 == rc2 : Family.Row<C>}, es: {rs1 == rs2 : Family.Row<C>},
    role: Shared.Class<
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,rc1))),
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,rs1))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rc1)))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rs1))))>) ->
    Shared.Class<
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,rc2))),
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,rs2))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rc2)))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rs2))))>:
  %ec : Shared.Class<
    Slots.Enabled(FamilyRef.present(C,Family.parent(C,_))),
    Slots.Enabled(FamilyRef.present(C,Family.parent(C,rs2))),
    Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,_)))),
    Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rs2))))>
  %es : Shared.Class<
    Slots.Enabled(FamilyRef.present(C,Family.parent(C,rc1))),
    Slots.Enabled(FamilyRef.present(C,Family.parent(C,_))),
    Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rc1)))),
    Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,_))))>
  role

def selected_opt_ast_to_core(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +c: Occurrence.At(ast), +opt: Maybe<&2,Occurrence.At(ast)>,
    slot: FamOcc.Selected(Occurrence.At(ast),ast_row_fn(ast),c,opt)) ->
    FamOcc.Selected(Occurrence.At(ast),Core.row_fn(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c,opt):
  match opt:
    case None{}: slot
    case Some{e}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      shared_class_cast(Occurrence.At(ast),
        CompileFamily.row_at(ast,c),Core.row_at(n,m,c),
        CompileFamily.row_at(ast,e),Core.row_at(n,m,e),
        Equal.sym(Family.Row<Occurrence.At(ast)>,Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c)),
        Equal.sym(Family.Row<Occurrence.At(ast)>,Core.row_at(n,m,e),CompileFamily.row_at(ast,e),Core.erase_row_eq(ast,root_fallback,e)),
        slot)

def selected_opt_core_to_ast(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +c: Occurrence.At(ast), +opt: Maybe<&2,Occurrence.At(ast)>,
    slot: FamOcc.Selected(Occurrence.At(ast),Core.row_fn(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c,opt)) ->
    FamOcc.Selected(Occurrence.At(ast),ast_row_fn(ast),c,opt):
  match opt:
    case None{}: slot
    case Some{e}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      shared_class_cast(Occurrence.At(ast),
        Core.row_at(n,m,c),CompileFamily.row_at(ast,c),
        Core.row_at(n,m,e),CompileFamily.row_at(ast,e),
        Core.erase_row_eq(ast,root_fallback,c),
        Core.erase_row_eq(ast,root_fallback,e),
        slot)

def cast_ast_selected(+ast: Traversal.AST, +c: Occurrence.At(ast),
    -s1: Maybe<&2,Occurrence.At(ast)>, -s2: Maybe<&2,Occurrence.At(ast)>,
    hs: {s1 == s2 : Maybe<&2,Occurrence.At(ast)>},
    slot: FamOcc.Selected(Occurrence.At(ast),ast_row_fn(ast),c,s1)) ->
    FamOcc.Selected(Occurrence.At(ast),ast_row_fn(ast),c,s2):
  %hs : FamOcc.Selected(Occurrence.At(ast),ast_row_fn(ast),c,_)
  slot

def ast_to_core_selected(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +c: Occurrence.At(ast),
    sbox: FamOcc.SelectedBox<Occurrence.At(ast),ast_row_fn(ast),c>) ->
    FamOcc.SelectedBox<Occurrence.At(ast),Core.row_fn(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c>:
  match sbox:
    case FamOcc.SelectedBox{slot}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      +esup: {Core.row_super(n,m,c) == Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)) : Maybe<&2,Occurrence.At(ast)>} =
        Equal.cong(Family.Row<Occurrence.At(ast)>,Maybe<&2,Occurrence.At(ast)>,
          Family.super(Occurrence.At(ast)),Core.row_at(n,m,c),CompileFamily.row_at(ast,c),
          Core.erase_row_eq(ast,root_fallback,c))
      FamOcc.SelectedBox{
        cast_selected_opt(n,m,c,
          Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),
          Core.row_super(n,m,c),
          Equal.sym(Maybe<&2,Occurrence.At(ast)>,Core.row_super(n,m,c),
            Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),esup),
          selected_opt_ast_to_core(ast,root_fallback,c,
            Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),slot))}

def core_to_ast_selected(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +c: Occurrence.At(ast),
    sbox: FamOcc.SelectedBox<Occurrence.At(ast),Core.row_fn(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c>) ->
    FamOcc.SelectedBox<Occurrence.At(ast),ast_row_fn(ast),c>:
  match sbox:
    case FamOcc.SelectedBox{slot}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      +esup: {Core.row_super(n,m,c) == Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)) : Maybe<&2,Occurrence.At(ast)>} =
        Equal.cong(Family.Row<Occurrence.At(ast)>,Maybe<&2,Occurrence.At(ast)>,
          Family.super(Occurrence.At(ast)),Core.row_at(n,m,c),CompileFamily.row_at(ast,c),
          Core.erase_row_eq(ast,root_fallback,c))
      FamOcc.SelectedBox{
        cast_ast_selected(ast,c,
          Core.row_super(n,m,c),
          Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),
          esup,
          selected_opt_core_to_ast(ast,root_fallback,c,Core.row_super(n,m,c),slot))}

def ast_to_core_edge(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    e: FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>) ->
    FamOcc.MapId<Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback))>:
  match e:
    case FamOcc.Ordinary{c,map}:
      FamOcc.Ordinary{c,ast_to_core_mapbox(ast,root_fallback,c,map)}
    case FamOcc.Inclusion{c,sbox}:
      FamOcc.Inclusion{c,ast_to_core_selected(ast,root_fallback,c,sbox)}

def ast_to_core_graph(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast)) ->
    Graph.Code<Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback))>>:
  Graph.Code{Fn.Code{c => c},Fn.Code{ast_to_core_edge(ast,root_fallback)}}

def interpret_ast_code(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>) ->
    Graph.Code<Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>>:
  Graph.compose(
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback))>,
    Vertex.Code<U>,Arrow.Code<U>,
    ast_to_core_graph(ast,root_fallback),
    Interpret.interpret_code(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s))

def CompiledIsModel(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +h: ConstraintFree(ast), -U: Data,
    +g: Graph.Code<Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  Model.IsModel(
    Compile.Symbols(ast),
    Compile.VocabVertices(ast,attachments),
    Compile.VocabEdges(ast,attachments),
    Compile.vocab_arity(ast,attachments),
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Vertex.Code<U>,Arrow.Code<U>,
    Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
      CompileFamily.family_code(ast,root_fallback),
      CompileFamily.roles_code(ast,root_fallback)),
    BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Compile.FormulaId(ast,root_fallback),
      Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
      Compile.formulas_code(ast,root_fallback,hnodup,attachments)),
    structural_meaning(ast,attachments,U),
    g)

def compiled_formula_valid(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +fid: Compile.FormulaId(ast,root_fallback)) ->
    Formula.Valid(Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
      Compile.vocab_arity(ast,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,root_fallback),
        CompileFamily.roles_code(ast,root_fallback)),
      Compile.formula_at(ast,root_fallback,hnodup,attachments,fid)):
  Bank.binding_observed(Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
    Compile.vocab_arity(ast,attachments),
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
      CompileFamily.family_code(ast,root_fallback),
      CompileFamily.roles_code(ast,root_fallback)),
    Compile.formula_at(ast,root_fallback,hnodup,attachments,fid),
    Compile.formulas_admitted_at(ast,root_fallback,hnodup,attachments,fid))

def compiled_formula_live(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +fid: Compile.FormulaId(ast,root_fallback)) ->
    FormulaSatisfaction.Live(Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Compile.formula_at(ast,root_fallback,hnodup,attachments,fid)):
  formula_live_of(Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
    Compile.vocab_arity(ast,attachments),
    Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
      CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback)),
    Compile.formula_at(ast,root_fallback,hnodup,attachments,fid),
    compiled_formula_valid(ast,root_fallback,hnodup,attachments,fid))

def compiled_holds_at(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +h: ConstraintFree(ast), -U: Data,
    +g: Graph.Code<Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>>,
    model: CompiledIsModel(ast,root_fallback,hnodup,attachments,h,U,g),
    +fid: Compile.FormulaId(ast,root_fallback)) ->
    FormulaSatisfaction.At(Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,structural_meaning(ast,attachments,U),g,
      Compile.formula_at(ast,root_fallback,hnodup,attachments,fid)):
  +f: Formula.Code<Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
    Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>> =
    Compile.formula_at(ast,root_fallback,hnodup,attachments,fid)
  model_holds_of(Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
    Compile.vocab_arity(ast,attachments),
    Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Vertex.Code<U>,Arrow.Code<U>,
    Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
      CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback)),
    BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Compile.FormulaId(ast,root_fallback),
      Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
      Compile.formulas_code(ast,root_fallback,hnodup,attachments)),
    structural_meaning(ast,attachments,U),
    g,model,f,
    compiled_formula_valid(ast,root_fallback,hnodup,attachments,fid),
    BankCode.contains(Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Compile.FormulaId(ast,root_fallback),
      Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
      Compile.formulas_code(ast,root_fallback,hnodup,attachments),fid,f,{==}))

def compiled_is_model_entry(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +h: ConstraintFree(ast), -U: Data,
    +g: Graph.Code<Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>>,
    by_fid: @+fid: Compile.FormulaId(ast,root_fallback) ->
      FormulaSatisfaction.At(Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
        Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Vertex.Code<U>,Arrow.Code<U>,structural_meaning(ast,attachments,U),g,
        Compile.formula_at(ast,root_fallback,hnodup,attachments,fid)),
    +p: Compile.Symbols(ast),
    +b: Graph.Code<Compile.VocabVertices(ast,attachments)(p),Compile.VocabEdges(ast,attachments)(p),
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
    +fid: Compile.FormulaId(ast,root_fallback),
    +f: Formula.Code<Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
    heq: {f == Compile.formula_at(ast,root_fallback,hnodup,attachments,fid) :
      Formula.Code<Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
        Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>},
    same: Formula.Same(Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      f,Formula.Formula{p,b})) ->
    Semantics.CodeSatisfies(Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,structural_meaning(ast,attachments,U),p,b,g):
  same_fid: Formula.Same(Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Compile.formula_at(ast,root_fallback,hnodup,attachments,fid),Formula.Formula{p,b}) =
    FormulaEquality.trans(Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Compile.formula_at(ast,root_fallback,hnodup,attachments,fid),f,Formula.Formula{p,b},
      formula_same_of_equal(Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
        Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Compile.formula_at(ast,root_fallback,hnodup,attachments,fid),f,
        Equal.sym(Formula.Code<Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
          Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
          f,Compile.formula_at(ast,root_fallback,hnodup,attachments,fid),heq)),
      same)
  FormulaSatisfaction.transport(Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
    Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Vertex.Code<U>,Arrow.Code<U>,
    structural_meaning(ast,attachments,U),
    p2 => b1 => b2 => sm => st =>
      Extension.meaning_respects(CompileInput.ConstraintId<ast>,
        Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
        Vertex.Code<U>,Arrow.Code<U>,
        Concrete.Meaning(U),structural_extra_meaning(ast,attachments,U),
        Concrete.respects(U),structural_extra_respects(ast,attachments,h,U),
        p2,b1,b2,sm,st),
    g,
    Compile.formula_at(ast,root_fallback,hnodup,attachments,fid),Formula.Formula{p,b},
    compiled_formula_live(ast,root_fallback,hnodup,attachments,fid),same_fid,by_fid(fid))

def compiled_is_model_step(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +h: ConstraintFree(ast), -U: Data,
    +g: Graph.Code<Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>>,
    by_fid: @+fid: Compile.FormulaId(ast,root_fallback) ->
      FormulaSatisfaction.At(Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
        Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Vertex.Code<U>,Arrow.Code<U>,structural_meaning(ast,attachments,U),g,
        Compile.formula_at(ast,root_fallback,hnodup,attachments,fid)),
    +p: Compile.Symbols(ast),
    +b: Graph.Code<Compile.VocabVertices(ast,attachments)(p),Compile.VocabEdges(ast,attachments)(p),
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
    dec: Diagram.Declared(Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
      Compile.vocab_arity(ast,attachments),
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Compile.FormulaId(ast,root_fallback),
        Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
        Compile.formulas_code(ast,root_fallback,hnodup,attachments)),
      p,b)) ->
    Semantics.CodeSatisfies(Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,structural_meaning(ast,attachments,U),p,b,g):
  match dec:
    case (valid_b,(fid,(f,(heq,same)))):
      compiled_is_model_entry(ast,root_fallback,hnodup,attachments,h,U,g,by_fid,p,b,fid,f,heq,same)

def compiled_is_model_of_ids(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +h: ConstraintFree(ast), -U: Data,
    +g: Graph.Code<Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>>,
    by_fid: @+fid: Compile.FormulaId(ast,root_fallback) ->
      FormulaSatisfaction.At(Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
        Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Vertex.Code<U>,Arrow.Code<U>,structural_meaning(ast,attachments,U),g,
        Compile.formula_at(ast,root_fallback,hnodup,attachments,fid))) ->
    CompiledIsModel(ast,root_fallback,hnodup,attachments,h,U,g):
  p => b => dec => compiled_is_model_step(ast,root_fallback,hnodup,attachments,h,U,g,by_fid,p,b,dec)

def map_slot_cast_roundtrip(-C: Data, -r1: Family.Row<C>, -r2: Family.Row<C>,
    +er: {r1 == r2 : Family.Row<C>},
    +slot: Slots.MapSlots<
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,r1))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,r1))))>) ->
    {map_slot_cast(C,r2,r1,Equal.sym(Family.Row<C>,r1,r2,er),map_slot_cast(C,r1,r2,er,slot)) == slot :
      Slots.MapSlots<
        Slots.Enabled(FamilyRef.present(C,Family.parent(C,r1))),
        Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,r1))))>}:
  %h@er : {map_slot_cast(C,_,r1,Equal.sym(Family.Row<C>,r1,_,h),map_slot_cast(C,r1,_,h,slot)) == slot :
    Slots.MapSlots<
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,r1))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,r1))))>}
  {==}

# LocalId conversions and Formula.Same across Core.erase_row_eq.
def mapbox_roundtrip_core(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +c: Occurrence.At(ast),
    +map: Family.MapBox<Occurrence.At(ast),Core.row_fn(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c>) ->
    {ast_to_core_mapbox(ast,root_fallback,c,core_to_ast_mapbox(ast,root_fallback,c,map)) == map :
      Family.MapBox<Occurrence.At(ast),Core.row_fn(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c>}:
  match map:
    case Family.MapBox{slot}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      Equal.cong(
        Slots.MapSlots<
          Slots.Enabled(FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,c))),
          Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(n,m,c))))>,
        Family.MapBox<Occurrence.At(ast),Core.row_fn(n,m),c>,
        sl => Family.MapBox{sl},
        map_slot_cast(Occurrence.At(ast),CompileFamily.row_at(ast,c),Core.row_at(n,m,c),
          Equal.sym(Family.Row<Occurrence.At(ast)>,Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c)),
          map_slot_cast(Occurrence.At(ast),Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c),slot)),
        slot,
        map_slot_cast_roundtrip(Occurrence.At(ast),Core.row_at(n,m,c),CompileFamily.row_at(ast,c),
          Core.erase_row_eq(ast,root_fallback,c),slot))

def shared_class_cast_roundtrip(-C: Data, -rc1: Family.Row<C>, -rc2: Family.Row<C>,
    -rs1: Family.Row<C>, -rs2: Family.Row<C>,
    +ec: {rc1 == rc2 : Family.Row<C>}, +es: {rs1 == rs2 : Family.Row<C>},
    +role: Shared.Class<
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,rc1))),
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,rs1))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rc1)))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rs1))))>) ->
    {shared_class_cast(C,rc2,rc1,rs2,rs1,
      Equal.sym(Family.Row<C>,rc1,rc2,ec),Equal.sym(Family.Row<C>,rs1,rs2,es),
      shared_class_cast(C,rc1,rc2,rs1,rs2,ec,es,role)) == role :
      Shared.Class<
        Slots.Enabled(FamilyRef.present(C,Family.parent(C,rc1))),
        Slots.Enabled(FamilyRef.present(C,Family.parent(C,rs1))),
        Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rc1)))),
        Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rs1))))>}:
  %hc@ec : {shared_class_cast(C,_,rc1,rs2,rs1,
    Equal.sym(Family.Row<C>,rc1,_,hc),Equal.sym(Family.Row<C>,rs1,rs2,es),
    shared_class_cast(C,rc1,_,rs1,rs2,hc,es,role)) == role :
    Shared.Class<
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,rc1))),
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,rs1))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rc1)))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rs1))))>}
  %hs@es : {shared_class_cast(C,rc1,rc1,_,rs1,
    Equal.sym(Family.Row<C>,rc1,rc1,{==}),Equal.sym(Family.Row<C>,rs1,_,hs),
    shared_class_cast(C,rc1,rc1,rs1,_,{==},hs,role)) == role :
    Shared.Class<
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,rc1))),
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,rs1))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rc1)))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rs1))))>}
  {==}

def selected_opt_roundtrip_core(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +c: Occurrence.At(ast), +opt: Maybe<&2,Occurrence.At(ast)>,
    +slot: FamOcc.Selected(Occurrence.At(ast),Core.row_fn(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c,opt)) ->
    {selected_opt_ast_to_core(ast,root_fallback,c,opt,selected_opt_core_to_ast(ast,root_fallback,c,opt,slot)) == slot :
      FamOcc.Selected(Occurrence.At(ast),Core.row_fn(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c,opt)}:
  match opt:
    case None{}:
      Index.absurd({slot == slot : Empty},slot)
    case Some{e}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      shared_class_cast_roundtrip(Occurrence.At(ast),
        Core.row_at(n,m,c),CompileFamily.row_at(ast,c),
        Core.row_at(n,m,e),CompileFamily.row_at(ast,e),
        Core.erase_row_eq(ast,root_fallback,c),
        Core.erase_row_eq(ast,root_fallback,e),
        slot)

def selected_cast_commute(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +c: Occurrence.At(ast),
    +s1: Maybe<&2,Occurrence.At(ast)>, +s2: Maybe<&2,Occurrence.At(ast)>,
    +hs: {s1 == s2 : Maybe<&2,Occurrence.At(ast)>},
    +slot: FamOcc.Selected(Occurrence.At(ast),Core.row_fn(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c,s1)) ->
    {cast_selected_opt(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c,s2,s1,
       Equal.sym(Maybe<&2,Occurrence.At(ast)>,s1,s2,hs),
       selected_opt_ast_to_core(ast,root_fallback,c,s2,
         cast_ast_selected(ast,c,s1,s2,hs,
           selected_opt_core_to_ast(ast,root_fallback,c,s1,slot)))) == slot :
      FamOcc.Selected(Occurrence.At(ast),Core.row_fn(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c,s1)}:
  %h@hs : {cast_selected_opt(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c,_,s1,
    Equal.sym(Maybe<&2,Occurrence.At(ast)>,s1,_,h),
    selected_opt_ast_to_core(ast,root_fallback,c,_,
      cast_ast_selected(ast,c,s1,_,h,
        selected_opt_core_to_ast(ast,root_fallback,c,s1,slot)))) == slot :
    FamOcc.Selected(Occurrence.At(ast),Core.row_fn(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c,s1)}
  selected_opt_roundtrip_core(ast,root_fallback,c,s1,slot)

def selected_roundtrip_core(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +c: Occurrence.At(ast),
    +sbox: FamOcc.SelectedBox<Occurrence.At(ast),Core.row_fn(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c>) ->
    {ast_to_core_selected(ast,root_fallback,c,core_to_ast_selected(ast,root_fallback,c,sbox)) == sbox :
      FamOcc.SelectedBox<Occurrence.At(ast),Core.row_fn(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c>}:
  match sbox:
    case FamOcc.SelectedBox{slot}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      +esup: {Core.row_super(n,m,c) == Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)) : Maybe<&2,Occurrence.At(ast)>} =
        Equal.cong(Family.Row<Occurrence.At(ast)>,Maybe<&2,Occurrence.At(ast)>,
          Family.super(Occurrence.At(ast)),Core.row_at(n,m,c),CompileFamily.row_at(ast,c),
          Core.erase_row_eq(ast,root_fallback,c))
      Equal.cong(
        FamOcc.Selected(Occurrence.At(ast),Core.row_fn(n,m),c,Core.row_super(n,m,c)),
        FamOcc.SelectedBox<Occurrence.At(ast),Core.row_fn(n,m),c>,
        sl => FamOcc.SelectedBox{sl},
        cast_selected_opt(n,m,c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),Core.row_super(n,m,c),
          Equal.sym(Maybe<&2,Occurrence.At(ast)>,Core.row_super(n,m,c),Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),esup),
          selected_opt_ast_to_core(ast,root_fallback,c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),
            cast_ast_selected(ast,c,Core.row_super(n,m,c),Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),esup,
              selected_opt_core_to_ast(ast,root_fallback,c,Core.row_super(n,m,c),slot)))),
        slot,
        selected_cast_commute(ast,root_fallback,c,Core.row_super(n,m,c),
          Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),esup,slot))

def class_slot_cast(-C: Data, -row1: Family.Row<C>, -row2: Family.Row<C>,
    er: {row1 == row2 : Family.Row<C>},
    slot: Slots.ClassSlots<
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,row1))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,row1))))>) ->
    Slots.ClassSlots<
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,row2))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,row2))))>:
  %er : Slots.ClassSlots<
    Slots.Enabled(FamilyRef.present(C,Family.parent(C,_))),
    Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,_))))>
  slot

def local_slot_vertex(-C: Data, +r0: C, +row: Family.Row<C>, +c: C,
    slot: Slots.ClassSlots<
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,row))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,row))))>) -> C:
  Canonical.vertex(C,r0,x => row,c,Family.ClassBox{slot})

def canonical_vertex_lookup_eq(-C: Data, +r0: C, -lookup: C -> Family.Row<C>, +c: C,
    +slot: Slots.ClassSlots<
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,lookup(c)))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,lookup(c)))))>) ->
    {Canonical.vertex(C,r0,lookup,c,Family.ClassBox{slot}) ==
     local_slot_vertex(C,r0,lookup(c),c,slot) : C}:
  match slot:
    case Slots.HeadClass{}: {==}
    case Slots.SourceClass{parent}: {==}
    case Slots.TargetClass{reference}: {==}

def canonical_vertex_mapbox_eq(-C: Data, +r0: C, +c: C,
    +row1: Family.Row<C>, +row2: Family.Row<C>,
    +er: {row1 == row2 : Family.Row<C>},
    +slot: Slots.ClassSlots<
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,row1))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,row1))))>) ->
    {local_slot_vertex(C,r0,row2,c,class_slot_cast(C,row1,row2,er,slot)) ==
     local_slot_vertex(C,r0,row1,c,slot) : C}:
  %h@er : {local_slot_vertex(C,r0,_,c,class_slot_cast(C,row1,_,h,slot)) ==
    local_slot_vertex(C,r0,row1,c,slot) : C}
  {==}

def mode_row_cast_eq(-C: Data, +r1: Family.Row<C>, +r2: Family.Row<C>,
    +er: {r1 == r2 : Family.Row<C>},
    +slot: Slots.MapSlots<
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,r1))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,r1))))>) ->
    {ShapeRoles.mode(FamilyRef.kind(C,Family.reference(C,r2)),
       ShapeRoles.map_role(
         Slots.Enabled(FamilyRef.present(C,Family.parent(C,r2))),
         Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,r2)))),
         map_slot_cast(C,r1,r2,er,slot))) ==
     ShapeRoles.mode(FamilyRef.kind(C,Family.reference(C,r1)),
       ShapeRoles.map_role(
         Slots.Enabled(FamilyRef.present(C,Family.parent(C,r1))),
         Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,r1)))),
         slot)) : Metadata.Mode}:
  %h@er : {ShapeRoles.mode(FamilyRef.kind(C,Family.reference(C,_)),
    ShapeRoles.map_role(
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,_))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,_)))),
      map_slot_cast(C,r1,_,h,slot))) ==
    ShapeRoles.mode(FamilyRef.kind(C,Family.reference(C,r1)),
      ShapeRoles.map_role(
        Slots.Enabled(FamilyRef.present(C,Family.parent(C,r1))),
        Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,r1)))),
        slot)) : Metadata.Mode}
  {==}

def ordinary_mode_cast_eq(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +c: Occurrence.At(ast),
    +slot: Slots.MapSlots<
      Slots.Enabled(FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c)))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c)))))>) ->
    {FamOcc.mode_function(Occurrence.At(ast),
       Core.core_root(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),
       Core.row_fn(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),
       FamOcc.Ordinary{c,ast_to_core_mapbox(ast,root_fallback,c,Family.MapBox{slot})}) ==
     FamOcc.mode_function(Occurrence.At(ast),
       CompileFamily.root_at(ast,root_fallback),
       ast_row_fn(ast),
       FamOcc.Ordinary{c,Family.MapBox{slot}}) : Metadata.Mode}:
  +n: Nat = Core.entry_count(ast)
  +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
  mode_row_cast_eq(Occurrence.At(ast),
    CompileFamily.row_at(ast,c),Core.row_at(n,m,c),
    Equal.sym(Family.Row<Occurrence.At(ast)>,Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c)),
    slot)

def map_range_cast_eq(-C: Data, +r1: Family.Row<C>, +r2: Family.Row<C>,
    +er: {r1 == r2 : Family.Row<C>},
    +slot: Slots.MapSlots<
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,r1))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,r1))))>) ->
    {LocalBank.slot_range(C,r2,
       Slots.Enabled(FamilyRef.present(C,Family.parent(C,r2))),
       Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,r2)))),
       map_slot_cast(C,r1,r2,er,slot)) ==
     LocalBank.slot_range(C,r1,
       Slots.Enabled(FamilyRef.present(C,Family.parent(C,r1))),
       Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,r1)))),
       slot) : Builtin.Range}:
  %h@er : {LocalBank.slot_range(C,_,
    Slots.Enabled(FamilyRef.present(C,Family.parent(C,_))),
    Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,_)))),
    map_slot_cast(C,r1,_,h,slot)) ==
    LocalBank.slot_range(C,r1,
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,r1))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,r1)))),
      slot) : Builtin.Range}
  {==}

def ast_to_core_local_id(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    id: LocalId.LocalId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>) ->
    LocalId.LocalId<Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback))>:
  match id:
    case LocalId.SetValued{c,Family.MapBox{slot},ord}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      LocalId.SetValued{
        c,
        ast_to_core_mapbox(ast,root_fallback,c,Family.MapBox{slot}),
        Equal.trans(Bool,
          LocalId.is_ordinary(FamOcc.mode_function(Occurrence.At(ast),Core.core_root(n,m),Core.row_fn(n,m),
            FamOcc.Ordinary{c,ast_to_core_mapbox(ast,root_fallback,c,Family.MapBox{slot})})),
          LocalId.is_ordinary(FamOcc.mode_function(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),
            FamOcc.Ordinary{c,Family.MapBox{slot}})),
          True{},
          Equal.cong(Metadata.Mode,Bool,LocalId.is_ordinary,
            FamOcc.mode_function(Occurrence.At(ast),Core.core_root(n,m),Core.row_fn(n,m),
              FamOcc.Ordinary{c,ast_to_core_mapbox(ast,root_fallback,c,Family.MapBox{slot})}),
            FamOcc.mode_function(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),
              FamOcc.Ordinary{c,Family.MapBox{slot}}),
            ordinary_mode_cast_eq(ast,root_fallback,c,slot)),
          ord)}
    case LocalId.Multiplicity{c,map}:
      LocalId.Multiplicity{c,ast_to_core_mapbox(ast,root_fallback,c,map)}
    case LocalId.Inclusion{c,sbox}:
      LocalId.Inclusion{c,ast_to_core_selected(ast,root_fallback,c,sbox)}
    case LocalId.Inverse{c,hp}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      LocalId.Inverse{c,
        Equal.trans(Bool,
          FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,c)),
          FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),
          True{},
          Equal.cong(Family.Row<Occurrence.At(ast)>,Bool,
            r => FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),r)),
            Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c)),
          hp)}
    case LocalId.Commutation{c,hp,hr}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      LocalId.Commutation{c,
        Equal.trans(Bool,
          FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,c)),
          FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),
          True{},
          Equal.cong(Family.Row<Occurrence.At(ast)>,Bool,
            r => FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),r)),
            Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c)),
          hp),
        Equal.trans(Bool,
          ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(n,m,c))),
          ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c)))),
          True{},
          Equal.cong(Family.Row<Occurrence.At(ast)>,Bool,
            r => ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),r))),
            Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c)),
          hr)}
    case LocalId.LiteralKey{c,hk,hp}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      LocalId.LiteralKey{c,
        Equal.trans(Syntax.DeclKind,
          FamilyRef.kind(Occurrence.At(ast),Core.row_ref(n,m,c)),
          FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c))),
          Syntax.ReferenceSet{},
          Equal.cong(Family.Row<Occurrence.At(ast)>,Syntax.DeclKind,
            r => FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),r)),
            Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c)),
          hk),
        Equal.trans(Bool,
          FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,c)),
          FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),
          True{},
          Equal.cong(Family.Row<Occurrence.At(ast)>,Bool,
            r => FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),r)),
            Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c)),
          hp)}

def core_to_ast_local_id(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    id: LocalId.LocalId<Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback))>) ->
    LocalId.LocalId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>:
  match id:
    case LocalId.SetValued{c,Family.MapBox{slot},ord}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      LocalId.SetValued{
        c,
        core_to_ast_mapbox(ast,root_fallback,c,Family.MapBox{slot}),
        Equal.trans(Bool,
          LocalId.is_ordinary(FamOcc.mode_function(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),
            FamOcc.Ordinary{c,core_to_ast_mapbox(ast,root_fallback,c,Family.MapBox{slot})})),
          LocalId.is_ordinary(FamOcc.mode_function(Occurrence.At(ast),Core.core_root(n,m),Core.row_fn(n,m),
            FamOcc.Ordinary{c,Family.MapBox{slot}})),
          True{},
          Equal.cong(Metadata.Mode,Bool,LocalId.is_ordinary,
            FamOcc.mode_function(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),
              FamOcc.Ordinary{c,core_to_ast_mapbox(ast,root_fallback,c,Family.MapBox{slot})}),
            FamOcc.mode_function(Occurrence.At(ast),Core.core_root(n,m),Core.row_fn(n,m),
              FamOcc.Ordinary{c,Family.MapBox{slot}}),
            mode_row_cast_eq(Occurrence.At(ast),Core.row_at(n,m,c),CompileFamily.row_at(ast,c),
              Core.erase_row_eq(ast,root_fallback,c),slot)),
          ord)}
    case LocalId.Multiplicity{c,map}:
      LocalId.Multiplicity{c,core_to_ast_mapbox(ast,root_fallback,c,map)}
    case LocalId.Inclusion{c,sbox}:
      LocalId.Inclusion{c,core_to_ast_selected(ast,root_fallback,c,sbox)}
    case LocalId.Inverse{c,hp}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      LocalId.Inverse{c,
        Equal.trans(Bool,
          FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),
          FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,c)),
          True{},
          Equal.sym(Bool,
            FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,c)),
            FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),
            Equal.cong(Family.Row<Occurrence.At(ast)>,Bool,
              r => FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),r)),
              Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c))),
          hp)}
    case LocalId.Commutation{c,hp,hr}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      LocalId.Commutation{c,
        Equal.trans(Bool,
          FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),
          FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,c)),
          True{},
          Equal.sym(Bool,
            FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,c)),
            FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),
            Equal.cong(Family.Row<Occurrence.At(ast)>,Bool,
              r => FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),r)),
              Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c))),
          hp),
        Equal.trans(Bool,
          ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c)))),
          ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(n,m,c))),
          True{},
          Equal.sym(Bool,
            ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(n,m,c))),
            ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c)))),
            Equal.cong(Family.Row<Occurrence.At(ast)>,Bool,
              r => ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),r))),
              Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c))),
          hr)}
    case LocalId.LiteralKey{c,hk,hp}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      LocalId.LiteralKey{c,
        Equal.trans(Syntax.DeclKind,
          FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c))),
          FamilyRef.kind(Occurrence.At(ast),Core.row_ref(n,m,c)),
          Syntax.ReferenceSet{},
          Equal.sym(Syntax.DeclKind,
            FamilyRef.kind(Occurrence.At(ast),Core.row_ref(n,m,c)),
            FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c))),
            Equal.cong(Family.Row<Occurrence.At(ast)>,Syntax.DeclKind,
              r => FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),r)),
              Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c))),
          hk),
        Equal.trans(Bool,
          FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),
          FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,c)),
          True{},
          Equal.sym(Bool,
            FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,c)),
            FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),
            Equal.cong(Family.Row<Occurrence.At(ast)>,Bool,
              r => FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),r)),
              Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c))),
          hp)}

# Transporting satisfaction of a single LocalId across Core.erase_row_eq.
def mapbox_ordinary_arrow_refl(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), -row1: Family.Row<Index.At(n)>,
    +slot: Slots.MapSlots<
      Slots.Enabled(FamilyRef.present(Index.At(n),Family.parent(Index.At(n),row1))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Family.reference(Index.At(n),row1))))>) ->
    {Interpret.ordinary_slot_arrow(n,U,m,s,d,
       Slots.Enabled(FamilyRef.present(Index.At(n),Family.parent(Index.At(n),row1))),
       Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Family.reference(Index.At(n),row1)))),
       slot) ==
     Interpret.ordinary_slot_arrow(n,U,m,s,d,
       Slots.Enabled(FamilyRef.present(Index.At(n),Family.parent(Index.At(n),row1))),
       Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Family.reference(Index.At(n),row1)))),
       slot) : Arrow.Code<U>}:
  {==}

def mapbox_ordinary_arrow_gen(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), -row1: Family.Row<Index.At(n)>, -row2: Family.Row<Index.At(n)>,
    +er2: {row1 == row2 : Family.Row<Index.At(n)>},
    +er_core: {Core.row_at(n,m,d) == row2 : Family.Row<Index.At(n)>},
    +slot: Slots.MapSlots<
      Slots.Enabled(FamilyRef.present(Index.At(n),Family.parent(Index.At(n),row1))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Family.reference(Index.At(n),row1))))>) ->
    {Interpret.ordinary_slot_arrow(n,U,m,s,d,
       Slots.Enabled(FamilyRef.present(Index.At(n),Family.parent(Index.At(n),row2))),
       Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Family.reference(Index.At(n),row2)))),
       map_slot_cast(Index.At(n),row1,row2,er2,slot)) ==
     Interpret.ordinary_slot_arrow(n,U,m,s,d,
       Slots.Enabled(FamilyRef.present(Index.At(n),Family.parent(Index.At(n),row1))),
       Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Family.reference(Index.At(n),row1)))),
       slot) : Arrow.Code<U>}:
  %h@er2 : {Interpret.ordinary_slot_arrow(n,U,m,s,d,
    Slots.Enabled(FamilyRef.present(Index.At(n),Family.parent(Index.At(n),_))),
    Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Family.reference(Index.At(n),_)))),
    map_slot_cast(Index.At(n),row1,_,h,slot)) ==
    Interpret.ordinary_slot_arrow(n,U,m,s,d,
      Slots.Enabled(FamilyRef.present(Index.At(n),Family.parent(Index.At(n),row1))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Family.reference(Index.At(n),row1)))),
      slot) : Arrow.Code<U>}
  {==}

def mapbox_ordinary_arrow_eq1(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Structural.Configuration<n,U>,
    +d: Index.At(n), -row1: Family.Row<Index.At(n)>,
    +er2: {row1 == Core.row_at(n,m,d) : Family.Row<Index.At(n)>},
    +slot: Slots.MapSlots<
      Slots.Enabled(FamilyRef.present(Index.At(n),Family.parent(Index.At(n),row1))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Family.reference(Index.At(n),row1))))>) ->
    {Interpret.ordinary_arrow(n,U,m,s,d,
       Family.MapBox{map_slot_cast(Index.At(n),row1,Core.row_at(n,m,d),er2,slot)}) ==
     Interpret.ordinary_slot_arrow(n,U,m,s,d,
       Slots.Enabled(FamilyRef.present(Index.At(n),Family.parent(Index.At(n),row1))),
       Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Index.At(n),Family.reference(Index.At(n),row1)))),
       slot) : Arrow.Code<U>}:
  mapbox_ordinary_arrow_gen(n,U,m,s,d,row1,Core.row_at(n,m,d),er2,{==},slot)

def map_source_local_eq(-C: Data, +r0: C, +c: C,
    +row1: Family.Row<C>, +row2: Family.Row<C>,
    +er: {row1 == row2 : Family.Row<C>},
    +slot: Slots.MapSlots<
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,row1))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,row1))))>) ->
    {local_slot_vertex(C,r0,row2,c,
       Slots.source(
         Slots.Enabled(FamilyRef.present(C,Family.parent(C,row2))),
         Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,row2)))),
         map_slot_cast(C,row1,row2,er,slot))) ==
     local_slot_vertex(C,r0,row1,c,
       Slots.source(
         Slots.Enabled(FamilyRef.present(C,Family.parent(C,row1))),
         Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,row1)))),
         slot)) : C}:
  %h@er : {local_slot_vertex(C,r0,_,c,
    Slots.source(
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,_))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,_)))),
      map_slot_cast(C,row1,_,h,slot))) ==
    local_slot_vertex(C,r0,row1,c,
      Slots.source(
        Slots.Enabled(FamilyRef.present(C,Family.parent(C,row1))),
        Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,row1)))),
        slot)) : C}
  {==}

def map_target_local_eq(-C: Data, +r0: C, +c: C,
    +row1: Family.Row<C>, +row2: Family.Row<C>,
    +er: {row1 == row2 : Family.Row<C>},
    +slot: Slots.MapSlots<
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,row1))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,row1))))>) ->
    {local_slot_vertex(C,r0,row2,c,
       Slots.target(
         Slots.Enabled(FamilyRef.present(C,Family.parent(C,row2))),
         Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,row2)))),
         map_slot_cast(C,row1,row2,er,slot))) ==
     local_slot_vertex(C,r0,row1,c,
       Slots.target(
         Slots.Enabled(FamilyRef.present(C,Family.parent(C,row1))),
         Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,row1)))),
         slot)) : C}:
  %h@er : {local_slot_vertex(C,r0,_,c,
    Slots.target(
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,_))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,_)))),
      map_slot_cast(C,row1,_,h,slot))) ==
    local_slot_vertex(C,r0,row1,c,
      Slots.target(
        Slots.Enabled(FamilyRef.present(C,Family.parent(C,row1))),
        Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,row1)))),
        slot)) : C}
  {==}

def ordinary_vertex_erase_eq(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +c: Occurrence.At(ast),
    +slot: Slots.MapSlots<
      Slots.Enabled(FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c)))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c)))))>,
    +v: Arity.Unary) ->
    {SchemaArrow.endpoint(Occurrence.At(ast),
       FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
       Roles.source_function(Occurrence.At(ast),Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),
         y => sl => Canonical.vertex(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),y,sl)),
       Roles.target_function(Occurrence.At(ast),Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),
         y => sl => Canonical.vertex(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),y,sl)),
       FamOcc.Ordinary{c,Family.MapBox{slot}},v) ==
     SchemaArrow.endpoint(Occurrence.At(ast),
       FamOcc.MapId<Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback))>,
       Roles.source_function(Occurrence.At(ast),Occurrence.At(ast),
         Core.core_root(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),
         Core.row_fn(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),
         y => sl => Canonical.vertex(Occurrence.At(ast),
           Core.core_root(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),
           Core.row_fn(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),y,sl)),
       Roles.target_function(Occurrence.At(ast),Occurrence.At(ast),
         Core.core_root(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),
         Core.row_fn(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),
         y => sl => Canonical.vertex(Occurrence.At(ast),
           Core.core_root(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),
           Core.row_fn(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),y,sl)),
       FamOcc.Ordinary{c,ast_to_core_mapbox(ast,root_fallback,c,Family.MapBox{slot})},v) : Occurrence.At(ast)}:
  match v:
    case Arity.Source{}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      +r0: Occurrence.At(ast) = CompileFamily.root_at(ast,root_fallback)
      +sl_ast: Slots.ClassSlots<
        Slots.Enabled(FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c)))),
        Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c)))))> =
        Slots.source(
          Slots.Enabled(FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c)))),
          Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c))))),
          slot)
      +sl_core: Slots.ClassSlots<
        Slots.Enabled(FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,c))),
        Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(n,m,c))))> =
        Slots.source(
          Slots.Enabled(FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,c))),
          Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(n,m,c)))),
          map_slot_cast(Occurrence.At(ast),CompileFamily.row_at(ast,c),Core.row_at(n,m,c),
            Equal.sym(Family.Row<Occurrence.At(ast)>,Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c)),
            slot))
      Equal.trans(Occurrence.At(ast),
        Canonical.vertex(Occurrence.At(ast),r0,ast_row_fn(ast),c,Family.ClassBox{sl_ast}),
        local_slot_vertex(Occurrence.At(ast),r0,CompileFamily.row_at(ast,c),c,sl_ast),
        Canonical.vertex(Occurrence.At(ast),r0,Core.row_fn(n,m),c,Family.ClassBox{sl_core}),
        canonical_vertex_lookup_eq(Occurrence.At(ast),r0,ast_row_fn(ast),c,sl_ast),
        Equal.sym(Occurrence.At(ast),
          Canonical.vertex(Occurrence.At(ast),r0,Core.row_fn(n,m),c,Family.ClassBox{sl_core}),
          local_slot_vertex(Occurrence.At(ast),r0,CompileFamily.row_at(ast,c),c,sl_ast),
          Equal.trans(Occurrence.At(ast),
            Canonical.vertex(Occurrence.At(ast),r0,Core.row_fn(n,m),c,Family.ClassBox{sl_core}),
            local_slot_vertex(Occurrence.At(ast),r0,Core.row_at(n,m,c),c,sl_core),
            local_slot_vertex(Occurrence.At(ast),r0,CompileFamily.row_at(ast,c),c,sl_ast),
            canonical_vertex_lookup_eq(Occurrence.At(ast),r0,Core.row_fn(n,m),c,sl_core),
            map_source_local_eq(Occurrence.At(ast),r0,c,CompileFamily.row_at(ast,c),Core.row_at(n,m,c),
              Equal.sym(Family.Row<Occurrence.At(ast)>,Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c)),
              slot))))
    case Arity.Target{}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      +r0: Occurrence.At(ast) = CompileFamily.root_at(ast,root_fallback)
      +sl_ast: Slots.ClassSlots<
        Slots.Enabled(FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c)))),
        Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c)))))> =
        Slots.target(
          Slots.Enabled(FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c)))),
          Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c))))),
          slot)
      +sl_core: Slots.ClassSlots<
        Slots.Enabled(FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,c))),
        Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(n,m,c))))> =
        Slots.target(
          Slots.Enabled(FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,c))),
          Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(n,m,c)))),
          map_slot_cast(Occurrence.At(ast),CompileFamily.row_at(ast,c),Core.row_at(n,m,c),
            Equal.sym(Family.Row<Occurrence.At(ast)>,Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c)),
            slot))
      Equal.trans(Occurrence.At(ast),
        Canonical.vertex(Occurrence.At(ast),r0,ast_row_fn(ast),c,Family.ClassBox{sl_ast}),
        local_slot_vertex(Occurrence.At(ast),r0,CompileFamily.row_at(ast,c),c,sl_ast),
        Canonical.vertex(Occurrence.At(ast),r0,Core.row_fn(n,m),c,Family.ClassBox{sl_core}),
        canonical_vertex_lookup_eq(Occurrence.At(ast),r0,ast_row_fn(ast),c,sl_ast),
        Equal.sym(Occurrence.At(ast),
          Canonical.vertex(Occurrence.At(ast),r0,Core.row_fn(n,m),c,Family.ClassBox{sl_core}),
          local_slot_vertex(Occurrence.At(ast),r0,CompileFamily.row_at(ast,c),c,sl_ast),
          Equal.trans(Occurrence.At(ast),
            Canonical.vertex(Occurrence.At(ast),r0,Core.row_fn(n,m),c,Family.ClassBox{sl_core}),
            local_slot_vertex(Occurrence.At(ast),r0,Core.row_at(n,m,c),c,sl_core),
            local_slot_vertex(Occurrence.At(ast),r0,CompileFamily.row_at(ast,c),c,sl_ast),
            canonical_vertex_lookup_eq(Occurrence.At(ast),r0,Core.row_fn(n,m),c,sl_core),
            map_target_local_eq(Occurrence.At(ast),r0,c,CompileFamily.row_at(ast,c),Core.row_at(n,m,c),
              Equal.sym(Family.Row<Occurrence.At(ast)>,Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c)),
              slot))))

def incl_sub_local_eq(-C: Data, +r0: C, +c: C,
    +rc1: Family.Row<C>, +rc2: Family.Row<C>,
    +rs1: Family.Row<C>, +rs2: Family.Row<C>,
    +ec: {rc1 == rc2 : Family.Row<C>}, +es: {rs1 == rs2 : Family.Row<C>},
    +role: Shared.Class<
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,rc1))),
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,rs1))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rc1)))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rs1))))>) ->
    {local_slot_vertex(C,r0,rc2,c,
       Shared.sub(
         Slots.Enabled(FamilyRef.present(C,Family.parent(C,rc2))),
         Slots.Enabled(FamilyRef.present(C,Family.parent(C,rs2))),
         Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rc2)))),
         Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rs2)))),
         shared_class_cast(C,rc1,rc2,rs1,rs2,ec,es,role))) ==
     local_slot_vertex(C,r0,rc1,c,
       Shared.sub(
         Slots.Enabled(FamilyRef.present(C,Family.parent(C,rc1))),
         Slots.Enabled(FamilyRef.present(C,Family.parent(C,rs1))),
         Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rc1)))),
         Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rs1)))),
         role)) : C}:
  %hc@ec : {local_slot_vertex(C,r0,_,c,
    Shared.sub(
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,_))),
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,rs2))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,_)))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rs2)))),
      shared_class_cast(C,rc1,_,rs1,rs2,hc,es,role))) ==
    local_slot_vertex(C,r0,rc1,c,
      Shared.sub(
        Slots.Enabled(FamilyRef.present(C,Family.parent(C,rc1))),
        Slots.Enabled(FamilyRef.present(C,Family.parent(C,rs1))),
        Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rc1)))),
        Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rs1)))),
        role)) : C}
  %hs@es : {local_slot_vertex(C,r0,rc1,c,
    Shared.sub(
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,rc1))),
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,_))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rc1)))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,_)))),
      shared_class_cast(C,rc1,rc1,rs1,_,{==},hs,role))) ==
    local_slot_vertex(C,r0,rc1,c,
      Shared.sub(
        Slots.Enabled(FamilyRef.present(C,Family.parent(C,rc1))),
        Slots.Enabled(FamilyRef.present(C,Family.parent(C,rs1))),
        Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rc1)))),
        Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rs1)))),
        role)) : C}
  {==}

def incl_sup_local_eq(-C: Data, +r0: C, +e: C,
    +rc1: Family.Row<C>, +rc2: Family.Row<C>,
    +rs1: Family.Row<C>, +rs2: Family.Row<C>,
    +ec: {rc1 == rc2 : Family.Row<C>}, +es: {rs1 == rs2 : Family.Row<C>},
    +role: Shared.Class<
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,rc1))),
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,rs1))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rc1)))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rs1))))>) ->
    {local_slot_vertex(C,r0,rs2,e,
       Shared.sup(
         Slots.Enabled(FamilyRef.present(C,Family.parent(C,rc2))),
         Slots.Enabled(FamilyRef.present(C,Family.parent(C,rs2))),
         Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rc2)))),
         Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rs2)))),
         shared_class_cast(C,rc1,rc2,rs1,rs2,ec,es,role))) ==
     local_slot_vertex(C,r0,rs1,e,
       Shared.sup(
         Slots.Enabled(FamilyRef.present(C,Family.parent(C,rc1))),
         Slots.Enabled(FamilyRef.present(C,Family.parent(C,rs1))),
         Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rc1)))),
         Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rs1)))),
         role)) : C}:
  %hc@ec : {local_slot_vertex(C,r0,rs2,e,
    Shared.sup(
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,_))),
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,rs2))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,_)))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rs2)))),
      shared_class_cast(C,rc1,_,rs1,rs2,hc,es,role))) ==
    local_slot_vertex(C,r0,rs1,e,
      Shared.sup(
        Slots.Enabled(FamilyRef.present(C,Family.parent(C,rc1))),
        Slots.Enabled(FamilyRef.present(C,Family.parent(C,rs1))),
        Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rc1)))),
        Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rs1)))),
        role)) : C}
  %hs@es : {local_slot_vertex(C,r0,_,e,
    Shared.sup(
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,rc1))),
      Slots.Enabled(FamilyRef.present(C,Family.parent(C,_))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rc1)))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,_)))),
      shared_class_cast(C,rc1,rc1,rs1,_,{==},hs,role))) ==
    local_slot_vertex(C,r0,rs1,e,
      Shared.sup(
        Slots.Enabled(FamilyRef.present(C,Family.parent(C,rc1))),
        Slots.Enabled(FamilyRef.present(C,Family.parent(C,rs1))),
        Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rc1)))),
        Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(C,Family.reference(C,rs1)))),
        role)) : C}
  {==}

def incl_src_dst_same_opt(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +c: Occurrence.At(ast), +opt: Maybe<&2,Occurrence.At(ast)>,
    +slot: FamOcc.Selected(Occurrence.At(ast),ast_row_fn(ast),c,opt)) ->
    ({Interpret.incl_src_decl(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c,opt,
        selected_opt_ast_to_core(ast,root_fallback,c,opt,slot)) ==
      Roles.source_inclusion(Occurrence.At(ast),Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),
        x => sl => Canonical.vertex(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),x,sl),
        c,opt,slot) : Occurrence.At(ast)} &
     {Interpret.incl_dst_decl(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c,opt,
        selected_opt_ast_to_core(ast,root_fallback,c,opt,slot)) ==
      Roles.target_inclusion(Occurrence.At(ast),Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),
        x => sl => Canonical.vertex(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),x,sl),
        c,opt,slot) : Occurrence.At(ast)}):
  match opt:
    case None{}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      +r0: Occurrence.At(ast) = CompileFamily.root_at(ast,root_fallback)
      Index.absurd(
        ({Interpret.incl_src_decl(n,m,c,None{},selected_opt_ast_to_core(ast,root_fallback,c,None{},slot)) ==
          Roles.source_inclusion(Occurrence.At(ast),Occurrence.At(ast),r0,ast_row_fn(ast),
            x => sl => Canonical.vertex(Occurrence.At(ast),r0,ast_row_fn(ast),x,sl),c,None{},slot) : Occurrence.At(ast)} &
         {Interpret.incl_dst_decl(n,m,c,None{},selected_opt_ast_to_core(ast,root_fallback,c,None{},slot)) ==
          Roles.target_inclusion(Occurrence.At(ast),Occurrence.At(ast),r0,ast_row_fn(ast),
            x => sl => Canonical.vertex(Occurrence.At(ast),r0,ast_row_fn(ast),x,sl),c,None{},slot) : Occurrence.At(ast)}),
        slot)
    case Some{e}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      +r0: Occurrence.At(ast) = CompileFamily.root_at(ast,root_fallback)
      +ec: {CompileFamily.row_at(ast,c) == Core.row_at(n,m,c) : Family.Row<Occurrence.At(ast)>} =
        Equal.sym(Family.Row<Occurrence.At(ast)>,Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c))
      +es: {CompileFamily.row_at(ast,e) == Core.row_at(n,m,e) : Family.Row<Occurrence.At(ast)>} =
        Equal.sym(Family.Row<Occurrence.At(ast)>,Core.row_at(n,m,e),CompileFamily.row_at(ast,e),Core.erase_row_eq(ast,root_fallback,e))
      +sub_ast: Slots.ClassSlots<
        Slots.Enabled(FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c)))),
        Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c)))))> =
        Shared.sub(
          Slots.Enabled(FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c)))),
          Slots.Enabled(FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,e)))),
          Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c))))),
          Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,e))))),
          slot)
      +sub_core: Slots.ClassSlots<
        Slots.Enabled(FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,c))),
        Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(n,m,c))))> =
        Shared.sub(
          Slots.Enabled(FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,c))),
          Slots.Enabled(FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,e))),
          Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(n,m,c)))),
          Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(n,m,e)))),
          shared_class_cast(Occurrence.At(ast),CompileFamily.row_at(ast,c),Core.row_at(n,m,c),
            CompileFamily.row_at(ast,e),Core.row_at(n,m,e),ec,es,slot))
      +sup_ast: Slots.ClassSlots<
        Slots.Enabled(FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,e)))),
        Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,e)))))> =
        Shared.sup(
          Slots.Enabled(FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c)))),
          Slots.Enabled(FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,e)))),
          Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c))))),
          Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,e))))),
          slot)
      +sup_core: Slots.ClassSlots<
        Slots.Enabled(FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,e))),
        Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(n,m,e))))> =
        Shared.sup(
          Slots.Enabled(FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,c))),
          Slots.Enabled(FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,e))),
          Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(n,m,c)))),
          Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(n,m,e)))),
          shared_class_cast(Occurrence.At(ast),CompileFamily.row_at(ast,c),Core.row_at(n,m,c),
            CompileFamily.row_at(ast,e),Core.row_at(n,m,e),ec,es,slot))
      (Equal.trans(Occurrence.At(ast),
         Canonical.vertex(Occurrence.At(ast),r0,Core.row_fn(n,m),c,Family.ClassBox{sub_core}),
         local_slot_vertex(Occurrence.At(ast),r0,CompileFamily.row_at(ast,c),c,sub_ast),
         Canonical.vertex(Occurrence.At(ast),r0,ast_row_fn(ast),c,Family.ClassBox{sub_ast}),
         Equal.trans(Occurrence.At(ast),
           Canonical.vertex(Occurrence.At(ast),r0,Core.row_fn(n,m),c,Family.ClassBox{sub_core}),
           local_slot_vertex(Occurrence.At(ast),r0,Core.row_at(n,m,c),c,sub_core),
           local_slot_vertex(Occurrence.At(ast),r0,CompileFamily.row_at(ast,c),c,sub_ast),
           canonical_vertex_lookup_eq(Occurrence.At(ast),r0,Core.row_fn(n,m),c,sub_core),
           incl_sub_local_eq(Occurrence.At(ast),r0,c,CompileFamily.row_at(ast,c),Core.row_at(n,m,c),
             CompileFamily.row_at(ast,e),Core.row_at(n,m,e),ec,es,slot)),
         Equal.sym(Occurrence.At(ast),
           Canonical.vertex(Occurrence.At(ast),r0,ast_row_fn(ast),c,Family.ClassBox{sub_ast}),
           local_slot_vertex(Occurrence.At(ast),r0,CompileFamily.row_at(ast,c),c,sub_ast),
           canonical_vertex_lookup_eq(Occurrence.At(ast),r0,ast_row_fn(ast),c,sub_ast))),
       Equal.trans(Occurrence.At(ast),
         Canonical.vertex(Occurrence.At(ast),r0,Core.row_fn(n,m),e,Family.ClassBox{sup_core}),
         local_slot_vertex(Occurrence.At(ast),r0,CompileFamily.row_at(ast,e),e,sup_ast),
         Canonical.vertex(Occurrence.At(ast),r0,ast_row_fn(ast),e,Family.ClassBox{sup_ast}),
         Equal.trans(Occurrence.At(ast),
           Canonical.vertex(Occurrence.At(ast),r0,Core.row_fn(n,m),e,Family.ClassBox{sup_core}),
           local_slot_vertex(Occurrence.At(ast),r0,Core.row_at(n,m,e),e,sup_core),
           local_slot_vertex(Occurrence.At(ast),r0,CompileFamily.row_at(ast,e),e,sup_ast),
           canonical_vertex_lookup_eq(Occurrence.At(ast),r0,Core.row_fn(n,m),e,sup_core),
           incl_sup_local_eq(Occurrence.At(ast),r0,e,CompileFamily.row_at(ast,c),Core.row_at(n,m,c),
             CompileFamily.row_at(ast,e),Core.row_at(n,m,e),ec,es,slot)),
         Equal.sym(Occurrence.At(ast),
           Canonical.vertex(Occurrence.At(ast),r0,ast_row_fn(ast),e,Family.ClassBox{sup_ast}),
           local_slot_vertex(Occurrence.At(ast),r0,CompileFamily.row_at(ast,e),e,sup_ast),
           canonical_vertex_lookup_eq(Occurrence.At(ast),r0,ast_row_fn(ast),e,sup_ast))))

def incl_src_dst_opt_eq_gen(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +c: Occurrence.At(ast),
    +opt_ast: Maybe<&2,Occurrence.At(ast)>,
    +opt_core: Maybe<&2,Occurrence.At(ast)>,
    +esup: {opt_core == opt_ast : Maybe<&2,Occurrence.At(ast)>}) ->
    @+sl: FamOcc.Selected(Occurrence.At(ast),ast_row_fn(ast),c,opt_ast) ->
      ({Interpret.incl_src_decl(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c,opt_core,
          cast_selected_opt(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c,opt_ast,opt_core,
            Equal.sym(Maybe<&2,Occurrence.At(ast)>,opt_core,opt_ast,esup),
            selected_opt_ast_to_core(ast,root_fallback,c,opt_ast,sl))) ==
        Roles.source_inclusion(Occurrence.At(ast),Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),
          x => z => Canonical.vertex(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),x,z),
          c,opt_ast,sl) : Occurrence.At(ast)} &
       {Interpret.incl_dst_decl(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c,opt_core,
          cast_selected_opt(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c,opt_ast,opt_core,
            Equal.sym(Maybe<&2,Occurrence.At(ast)>,opt_core,opt_ast,esup),
            selected_opt_ast_to_core(ast,root_fallback,c,opt_ast,sl))) ==
        Roles.target_inclusion(Occurrence.At(ast),Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),
          x => z => Canonical.vertex(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),x,z),
          c,opt_ast,sl) : Occurrence.At(ast)}):
  %h@esup : @+sl: FamOcc.Selected(Occurrence.At(ast),ast_row_fn(ast),c,_) ->
    ({Interpret.incl_src_decl(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c,opt_core,
        cast_selected_opt(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c,_,opt_core,
          Equal.sym(Maybe<&2,Occurrence.At(ast)>,opt_core,_,h),
          selected_opt_ast_to_core(ast,root_fallback,c,_,sl))) ==
      Roles.source_inclusion(Occurrence.At(ast),Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),
        x => z => Canonical.vertex(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),x,z),
        c,_,sl) : Occurrence.At(ast)} &
     {Interpret.incl_dst_decl(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c,opt_core,
        cast_selected_opt(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c,_,opt_core,
          Equal.sym(Maybe<&2,Occurrence.At(ast)>,opt_core,_,h),
          selected_opt_ast_to_core(ast,root_fallback,c,_,sl))) ==
      Roles.target_inclusion(Occurrence.At(ast),Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),
        x => z => Canonical.vertex(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),x,z),
        c,_,sl) : Occurrence.At(ast)})
  sl => incl_src_dst_same_opt(ast,root_fallback,c,opt_core,sl)

def incl_src_dst_opt_eq(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +c: Occurrence.At(ast),
    +opt_ast: Maybe<&2,Occurrence.At(ast)>,
    +opt_core: Maybe<&2,Occurrence.At(ast)>,
    +esup: {opt_core == opt_ast : Maybe<&2,Occurrence.At(ast)>},
    +slot: FamOcc.Selected(Occurrence.At(ast),ast_row_fn(ast),c,opt_ast)) ->
    ({Interpret.incl_src_decl(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c,opt_core,
        cast_selected_opt(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c,opt_ast,opt_core,
          Equal.sym(Maybe<&2,Occurrence.At(ast)>,opt_core,opt_ast,esup),
          selected_opt_ast_to_core(ast,root_fallback,c,opt_ast,slot))) ==
      Roles.source_inclusion(Occurrence.At(ast),Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),
        x => sl => Canonical.vertex(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),x,sl),
        c,opt_ast,slot) : Occurrence.At(ast)} &
     {Interpret.incl_dst_decl(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c,opt_core,
        cast_selected_opt(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c,opt_ast,opt_core,
          Equal.sym(Maybe<&2,Occurrence.At(ast)>,opt_core,opt_ast,esup),
          selected_opt_ast_to_core(ast,root_fallback,c,opt_ast,slot))) ==
      Roles.target_inclusion(Occurrence.At(ast),Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),
        x => sl => Canonical.vertex(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),x,sl),
        c,opt_ast,slot) : Occurrence.At(ast)}):
  incl_src_dst_opt_eq_gen(ast,root_fallback,c,opt_ast,opt_core,esup)(slot)

def type_pair_fst(-A: Type, -B: Type, p: A & B) -> A:
  match p:
    case (a,b): a

def type_pair_snd(-A: Type, -B: Type, p: A & B) -> B:
  match p:
    case (a,b): b

def incl_translated_v(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    -U: Data, +s: Structural.Configuration<Core.entry_count(ast),U>,
    +c: Occurrence.At(ast),
    +slot: FamOcc.Selected(Occurrence.At(ast),ast_row_fn(ast),c,
      Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c))),
    +v: Arity.Unary) ->
    {Structural.head_at(Core.entry_count(ast),U,s,
       SchemaArrow.endpoint(Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
         Roles.source_function(Occurrence.At(ast),Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),
           x => sl => Canonical.vertex(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),x,sl)),
         Roles.target_function(Occurrence.At(ast),Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),
           x => sl => Canonical.vertex(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),x,sl)),
         FamOcc.Inclusion{c,FamOcc.SelectedBox{slot}},v)) ==
     Structural.head_at(Core.entry_count(ast),U,s,
       SchemaArrow.endpoint(Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback))>,
         Roles.source_function(Occurrence.At(ast),Occurrence.At(ast),Core.core_root(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),Core.row_fn(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),
           x => sl => Canonical.vertex(Occurrence.At(ast),Core.core_root(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),Core.row_fn(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),x,sl)),
         Roles.target_function(Occurrence.At(ast),Occurrence.At(ast),Core.core_root(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),Core.row_fn(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),
           x => sl => Canonical.vertex(Occurrence.At(ast),Core.core_root(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),Core.row_fn(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),x,sl)),
         FamOcc.Inclusion{c,ast_to_core_selected(ast,root_fallback,c,FamOcc.SelectedBox{slot})},v)) : Vertex.Code<U>}:
  match v:
    case Arity.Source{}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      +r0: Occurrence.At(ast) = CompileFamily.root_at(ast,root_fallback)
      +esup: {Core.row_super(n,m,c) == Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)) : Maybe<&2,Occurrence.At(ast)>} =
        Equal.cong(Family.Row<Occurrence.At(ast)>,Maybe<&2,Occurrence.At(ast)>,
          Family.super(Occurrence.At(ast)),Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c))
      epair: ({Interpret.incl_src_decl(n,m,c,Core.row_super(n,m,c),
                  cast_selected_opt(n,m,c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),Core.row_super(n,m,c),
                    Equal.sym(Maybe<&2,Occurrence.At(ast)>,Core.row_super(n,m,c),Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),esup),
                    selected_opt_ast_to_core(ast,root_fallback,c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),slot))) ==
                Roles.source_inclusion(Occurrence.At(ast),Occurrence.At(ast),r0,ast_row_fn(ast),
                  x => sl => Canonical.vertex(Occurrence.At(ast),r0,ast_row_fn(ast),x,sl),
                  c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),slot) : Occurrence.At(ast)} &
               {Interpret.incl_dst_decl(n,m,c,Core.row_super(n,m,c),
                  cast_selected_opt(n,m,c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),Core.row_super(n,m,c),
                    Equal.sym(Maybe<&2,Occurrence.At(ast)>,Core.row_super(n,m,c),Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),esup),
                    selected_opt_ast_to_core(ast,root_fallback,c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),slot))) ==
                Roles.target_inclusion(Occurrence.At(ast),Occurrence.At(ast),r0,ast_row_fn(ast),
                  x => sl => Canonical.vertex(Occurrence.At(ast),r0,ast_row_fn(ast),x,sl),
                  c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),slot) : Occurrence.At(ast)}) =
        incl_src_dst_opt_eq(ast,root_fallback,c,
          Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),Core.row_super(n,m,c),esup,slot)
      Equal.cong(Occurrence.At(ast),Vertex.Code<U>,d => Structural.head_at(n,U,s,d),
        Roles.source_inclusion(Occurrence.At(ast),Occurrence.At(ast),r0,ast_row_fn(ast),
          x => sl => Canonical.vertex(Occurrence.At(ast),r0,ast_row_fn(ast),x,sl),
          c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),slot),
        Interpret.incl_src_decl(n,m,c,Core.row_super(n,m,c),
          cast_selected_opt(n,m,c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),Core.row_super(n,m,c),
            Equal.sym(Maybe<&2,Occurrence.At(ast)>,Core.row_super(n,m,c),Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),esup),
            selected_opt_ast_to_core(ast,root_fallback,c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),slot))),
        Equal.sym(Occurrence.At(ast),
          Interpret.incl_src_decl(n,m,c,Core.row_super(n,m,c),
            cast_selected_opt(n,m,c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),Core.row_super(n,m,c),
              Equal.sym(Maybe<&2,Occurrence.At(ast)>,Core.row_super(n,m,c),Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),esup),
              selected_opt_ast_to_core(ast,root_fallback,c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),slot))),
          Roles.source_inclusion(Occurrence.At(ast),Occurrence.At(ast),r0,ast_row_fn(ast),
            x => sl => Canonical.vertex(Occurrence.At(ast),r0,ast_row_fn(ast),x,sl),
            c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),slot),
          type_pair_fst(
            {Interpret.incl_src_decl(n,m,c,Core.row_super(n,m,c),
               cast_selected_opt(n,m,c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),Core.row_super(n,m,c),
                 Equal.sym(Maybe<&2,Occurrence.At(ast)>,Core.row_super(n,m,c),Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),esup),
                 selected_opt_ast_to_core(ast,root_fallback,c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),slot))) ==
             Roles.source_inclusion(Occurrence.At(ast),Occurrence.At(ast),r0,ast_row_fn(ast),
               x => sl => Canonical.vertex(Occurrence.At(ast),r0,ast_row_fn(ast),x,sl),
               c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),slot) : Occurrence.At(ast)},
            {Interpret.incl_dst_decl(n,m,c,Core.row_super(n,m,c),
               cast_selected_opt(n,m,c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),Core.row_super(n,m,c),
                 Equal.sym(Maybe<&2,Occurrence.At(ast)>,Core.row_super(n,m,c),Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),esup),
                 selected_opt_ast_to_core(ast,root_fallback,c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),slot))) ==
             Roles.target_inclusion(Occurrence.At(ast),Occurrence.At(ast),r0,ast_row_fn(ast),
               x => sl => Canonical.vertex(Occurrence.At(ast),r0,ast_row_fn(ast),x,sl),
               c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),slot) : Occurrence.At(ast)},
            epair)))
    case Arity.Target{}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      +r0: Occurrence.At(ast) = CompileFamily.root_at(ast,root_fallback)
      +esup: {Core.row_super(n,m,c) == Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)) : Maybe<&2,Occurrence.At(ast)>} =
        Equal.cong(Family.Row<Occurrence.At(ast)>,Maybe<&2,Occurrence.At(ast)>,
          Family.super(Occurrence.At(ast)),Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c))
      epair: ({Interpret.incl_src_decl(n,m,c,Core.row_super(n,m,c),
                  cast_selected_opt(n,m,c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),Core.row_super(n,m,c),
                    Equal.sym(Maybe<&2,Occurrence.At(ast)>,Core.row_super(n,m,c),Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),esup),
                    selected_opt_ast_to_core(ast,root_fallback,c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),slot))) ==
                Roles.source_inclusion(Occurrence.At(ast),Occurrence.At(ast),r0,ast_row_fn(ast),
                  x => sl => Canonical.vertex(Occurrence.At(ast),r0,ast_row_fn(ast),x,sl),
                  c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),slot) : Occurrence.At(ast)} &
               {Interpret.incl_dst_decl(n,m,c,Core.row_super(n,m,c),
                  cast_selected_opt(n,m,c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),Core.row_super(n,m,c),
                    Equal.sym(Maybe<&2,Occurrence.At(ast)>,Core.row_super(n,m,c),Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),esup),
                    selected_opt_ast_to_core(ast,root_fallback,c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),slot))) ==
                Roles.target_inclusion(Occurrence.At(ast),Occurrence.At(ast),r0,ast_row_fn(ast),
                  x => sl => Canonical.vertex(Occurrence.At(ast),r0,ast_row_fn(ast),x,sl),
                  c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),slot) : Occurrence.At(ast)}) =
        incl_src_dst_opt_eq(ast,root_fallback,c,
          Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),Core.row_super(n,m,c),esup,slot)
      Equal.cong(Occurrence.At(ast),Vertex.Code<U>,d => Structural.head_at(n,U,s,d),
        Roles.target_inclusion(Occurrence.At(ast),Occurrence.At(ast),r0,ast_row_fn(ast),
          x => sl => Canonical.vertex(Occurrence.At(ast),r0,ast_row_fn(ast),x,sl),
          c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),slot),
        Interpret.incl_dst_decl(n,m,c,Core.row_super(n,m,c),
          cast_selected_opt(n,m,c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),Core.row_super(n,m,c),
            Equal.sym(Maybe<&2,Occurrence.At(ast)>,Core.row_super(n,m,c),Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),esup),
            selected_opt_ast_to_core(ast,root_fallback,c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),slot))),
        Equal.sym(Occurrence.At(ast),
          Interpret.incl_dst_decl(n,m,c,Core.row_super(n,m,c),
            cast_selected_opt(n,m,c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),Core.row_super(n,m,c),
              Equal.sym(Maybe<&2,Occurrence.At(ast)>,Core.row_super(n,m,c),Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),esup),
              selected_opt_ast_to_core(ast,root_fallback,c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),slot))),
          Roles.target_inclusion(Occurrence.At(ast),Occurrence.At(ast),r0,ast_row_fn(ast),
            x => sl => Canonical.vertex(Occurrence.At(ast),r0,ast_row_fn(ast),x,sl),
            c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),slot),
          type_pair_snd(
            {Interpret.incl_src_decl(n,m,c,Core.row_super(n,m,c),
               cast_selected_opt(n,m,c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),Core.row_super(n,m,c),
                 Equal.sym(Maybe<&2,Occurrence.At(ast)>,Core.row_super(n,m,c),Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),esup),
                 selected_opt_ast_to_core(ast,root_fallback,c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),slot))) ==
             Roles.source_inclusion(Occurrence.At(ast),Occurrence.At(ast),r0,ast_row_fn(ast),
               x => sl => Canonical.vertex(Occurrence.At(ast),r0,ast_row_fn(ast),x,sl),
               c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),slot) : Occurrence.At(ast)},
            {Interpret.incl_dst_decl(n,m,c,Core.row_super(n,m,c),
               cast_selected_opt(n,m,c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),Core.row_super(n,m,c),
                 Equal.sym(Maybe<&2,Occurrence.At(ast)>,Core.row_super(n,m,c),Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),esup),
                 selected_opt_ast_to_core(ast,root_fallback,c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),slot))) ==
             Roles.target_inclusion(Occurrence.At(ast),Occurrence.At(ast),r0,ast_row_fn(ast),
               x => sl => Canonical.vertex(Occurrence.At(ast),r0,ast_row_fn(ast),x,sl),
               c,Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),slot) : Occurrence.At(ast)},
            epair)))

def mult_translated_same(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    -U: Data, +s: Structural.Configuration<Core.entry_count(ast),U>,
    +c: Occurrence.At(ast),
    +slot: Slots.MapSlots<
      Slots.Enabled(FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c)))),
      Slots.Enabled(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c)))))>,
    +rng1: Builtin.Range, +rng2: Builtin.Range,
    +erng: {rng1 == rng2 : Builtin.Range}) ->
    Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>,
      Formula.Formula{
        Builtin.TargetMultiplicity{rng1},
        Graph.compose(Arity.Unary,Unit,
          Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Vertex.Code<U>,Arrow.Code<U>,
          SchemaArrow.binding(Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
            LocalBank.role_graph(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast)),
            FamOcc.Ordinary{c,Family.MapBox{slot}}),
          interpret_ast_code(ast,root_fallback,U,s))},
      Formula.Formula{
        Builtin.TargetMultiplicity{rng2},
        Graph.compose(Arity.Unary,Unit,
          Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback))>,
          Vertex.Code<U>,Arrow.Code<U>,
          SchemaArrow.binding(Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback))>,
            LocalBank.role_graph(Occurrence.At(ast),Core.core_root(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),Core.row_fn(Core.entry_count(ast),Core.erase_code(ast,root_fallback))),
            FamOcc.Ordinary{c,ast_to_core_mapbox(ast,root_fallback,c,Family.MapBox{slot})}),
          Interpret.interpret_code(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s))}):
  %h@erng : Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>,
    Formula.Formula{
      Builtin.TargetMultiplicity{rng1},
      Graph.compose(Arity.Unary,Unit,
        Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Vertex.Code<U>,Arrow.Code<U>,
        SchemaArrow.binding(Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          LocalBank.role_graph(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast)),
          FamOcc.Ordinary{c,Family.MapBox{slot}}),
        interpret_ast_code(ast,root_fallback,U,s))},
    Formula.Formula{
      Builtin.TargetMultiplicity{_},
      Graph.compose(Arity.Unary,Unit,
        Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback))>,
        Vertex.Code<U>,Arrow.Code<U>,
        SchemaArrow.binding(Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback))>,
          LocalBank.role_graph(Occurrence.At(ast),Core.core_root(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),Core.row_fn(Core.entry_count(ast),Core.erase_code(ast,root_fallback))),
          FamOcc.Ordinary{c,ast_to_core_mapbox(ast,root_fallback,c,Family.MapBox{slot})}),
        Interpret.interpret_code(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s))})
  +n: Nat = Core.entry_count(ast)
  +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
  +r0: Occurrence.At(ast) = CompileFamily.root_at(ast,root_fallback)
  ({==},
   (v => Equal.cong(Occurrence.At(ast),Vertex.Code<U>,d => Structural.head_at(n,U,s,d),
           SchemaArrow.endpoint(Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
             Roles.source_function(Occurrence.At(ast),Occurrence.At(ast),r0,ast_row_fn(ast),y => sl => Canonical.vertex(Occurrence.At(ast),r0,ast_row_fn(ast),y,sl)),
             Roles.target_function(Occurrence.At(ast),Occurrence.At(ast),r0,ast_row_fn(ast),y => sl => Canonical.vertex(Occurrence.At(ast),r0,ast_row_fn(ast),y,sl)),
             FamOcc.Ordinary{c,Family.MapBox{slot}},v),
           SchemaArrow.endpoint(Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),Core.core_family(n,m)>,
             Roles.source_function(Occurrence.At(ast),Occurrence.At(ast),r0,Core.row_fn(n,m),y => sl => Canonical.vertex(Occurrence.At(ast),r0,Core.row_fn(n,m),y,sl)),
             Roles.target_function(Occurrence.At(ast),Occurrence.At(ast),r0,Core.row_fn(n,m),y => sl => Canonical.vertex(Occurrence.At(ast),r0,Core.row_fn(n,m),y,sl)),
             FamOcc.Ordinary{c,ast_to_core_mapbox(ast,root_fallback,c,Family.MapBox{slot})},v),
           ordinary_vertex_erase_eq(ast,root_fallback,c,slot,v)),
    u => {==}))

def parent_or_self_ast_eq(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), +c: Occurrence.At(ast)) ->
    {FamilyRef.get(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c)),c) ==
     Interpret.parent_or_self(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c) : Occurrence.At(ast)}:
  +n: Nat = Core.entry_count(ast)
  +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
  Equal.sym(Occurrence.At(ast),
    Interpret.parent_or_self(n,m,c),
    FamilyRef.get(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c)),c),
    Equal.cong(Family.Row<Occurrence.At(ast)>,Occurrence.At(ast),
      r => FamilyRef.get(Occurrence.At(ast),Family.parent(Occurrence.At(ast),r),c),
      Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c)))

def inv_translated_v(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    -U: Data, +s: Structural.Configuration<Core.entry_count(ast),U>,
    +c: Occurrence.At(ast),
    +hp: LocalId.ParentAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c),
    +v: Arity.Opposite) ->
    {Structural.head_at(Core.entry_count(ast),U,s,
       Canonical.vertex(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),c,
         Family.ClassBox{ShapeBindings.inverse_vertex(
           Family.shape(Occurrence.At(ast),CompileFamily.row_at(ast,c)),
           LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),hp),
           v)})) ==
     Structural.head_at(Core.entry_count(ast),U,s,
       Canonical.vertex(Occurrence.At(ast),Core.core_root(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),
         Core.row_fn(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c,
         Family.ClassBox{ShapeBindings.inverse_vertex(
           Core.row_shape(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),
           LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Core.row_parent(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c)),
             Equal.trans(Bool,
               FamilyRef.present(Occurrence.At(ast),Core.row_parent(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c)),
               FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),
               True{},
               Equal.cong(Family.Row<Occurrence.At(ast)>,Bool,r => FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),r)),
                 Core.row_at(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),CompileFamily.row_at(ast,c),
                 Core.erase_row_eq(ast,root_fallback,c)),
               hp)),
           v)})) : Vertex.Code<U>}:
  match v:
    case Arity.Left{}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      Equal.cong(Occurrence.At(ast),Vertex.Code<U>,d => Structural.head_at(n,U,s,d),
        FamilyRef.get(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c)),c),
        Interpret.parent_or_self(n,m,c),
        parent_or_self_ast_eq(ast,root_fallback,c))
    case Arity.Right{}: {==}

def inv_translated_e(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    -U: Data, +s: Structural.Configuration<Core.entry_count(ast),U>,
    +c: Occurrence.At(ast),
    +hp: LocalId.ParentAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c),
    +b: Bool) ->
    {Interpret.ordinary_arrow(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s,c,
       ast_to_core_mapbox(ast,root_fallback,c,
         Family.MapBox{ShapeBindings.inverse_edge(
           Family.shape(Occurrence.At(ast),CompileFamily.row_at(ast,c)),
           LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),hp),
           b)})) ==
     Interpret.ordinary_arrow(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s,c,
       Family.MapBox{ShapeBindings.inverse_edge(
         Core.row_shape(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),
         LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Core.row_parent(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c)),
           Equal.trans(Bool,
             FamilyRef.present(Occurrence.At(ast),Core.row_parent(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c)),
             FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),
             True{},
             Equal.cong(Family.Row<Occurrence.At(ast)>,Bool,r => FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),r)),
               Core.row_at(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),CompileFamily.row_at(ast,c),
               Core.erase_row_eq(ast,root_fallback,c)),
             hp)),
         b)}) : Arrow.Code<U>}:
  match b:
    case False{}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      mapbox_ordinary_arrow_eq1(n,U,m,s,c,CompileFamily.row_at(ast,c),
        Equal.sym(Family.Row<Occurrence.At(ast)>,Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c)),
        Slots.HeadMap{LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),hp)})
    case True{}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      mapbox_ordinary_arrow_eq1(n,U,m,s,c,CompileFamily.row_at(ast,c),
        Equal.sym(Family.Row<Occurrence.At(ast)>,Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c)),
        Slots.ParentMap{LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),hp)})

def inv_translated_same(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    -U: Data, +s: Structural.Configuration<Core.entry_count(ast),U>,
    +c: Occurrence.At(ast),
    +hp: LocalId.ParentAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c)) ->
    Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>,
      Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,
        Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Vertex.Code<U>,Arrow.Code<U>,
        LocalBank.formula_at(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),
          LocalId.Inverse{c,hp}),
        interpret_ast_code(ast,root_fallback,U,s)),
      Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,
        Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback))>,
        Vertex.Code<U>,Arrow.Code<U>,
        local_formula(Core.entry_count(ast),Core.erase_code(ast,root_fallback),
          ast_to_core_local_id(ast,root_fallback,LocalId.Inverse{c,hp})),
        Interpret.interpret_code(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s))):
  ({==},
   (v => inv_translated_v(ast,root_fallback,U,s,c,hp,v),
    b => inv_translated_e(ast,root_fallback,U,s,c,hp,b)))

def target_or_self_ast_eq(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), +c: Occurrence.At(ast)) ->
    {FamilyRef.get(Occurrence.At(ast),FamilyRef.target(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c))),c) ==
     Interpret.target_or_self(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c) : Occurrence.At(ast)}:
  +n: Nat = Core.entry_count(ast)
  +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
  Equal.sym(Occurrence.At(ast),
    Interpret.target_or_self(n,m,c),
    FamilyRef.get(Occurrence.At(ast),FamilyRef.target(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c))),c),
    Equal.cong(Family.Row<Occurrence.At(ast)>,Occurrence.At(ast),
      r => FamilyRef.get(Occurrence.At(ast),FamilyRef.target(Occurrence.At(ast),Family.reference(Occurrence.At(ast),r)),c),
      Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c)))

def comm_translated_v(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    -U: Data, +s: Structural.Configuration<Core.entry_count(ast),U>,
    +c: Occurrence.At(ast),
    +hp: LocalId.ParentAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c),
    +hr: LocalId.ReferenceAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c),
    +v: Arity.Triangle) ->
    {Structural.head_at(Core.entry_count(ast),U,s,
       Canonical.vertex(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),c,
         Family.ClassBox{ShapeBindings.triangle_vertex(
           Family.shape(Occurrence.At(ast),CompileFamily.row_at(ast,c)),
           LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),hp),
           LocalId.to_enabled(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c)))),hr),
           v)})) ==
     Structural.head_at(Core.entry_count(ast),U,s,
       Canonical.vertex(Occurrence.At(ast),Core.core_root(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),
         Core.row_fn(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c,
         Family.ClassBox{ShapeBindings.triangle_vertex(
           Core.row_shape(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),
           LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Core.row_parent(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c)),
             Equal.trans(Bool,
               FamilyRef.present(Occurrence.At(ast),Core.row_parent(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c)),
               FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),
               True{},
               Equal.cong(Family.Row<Occurrence.At(ast)>,Bool,r => FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),r)),
                 Core.row_at(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),CompileFamily.row_at(ast,c),
                 Core.erase_row_eq(ast,root_fallback,c)),
               hp)),
           LocalId.to_enabled(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c))),
             Equal.trans(Bool,
               ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c))),
               ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c)))),
               True{},
               Equal.cong(Family.Row<Occurrence.At(ast)>,Bool,r => ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),r))),
                 Core.row_at(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),CompileFamily.row_at(ast,c),
                 Core.erase_row_eq(ast,root_fallback,c)),
               hr)),
           v)})) : Vertex.Code<U>}:
  match v:
    case Arity.First{}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      Equal.cong(Occurrence.At(ast),Vertex.Code<U>,d => Structural.head_at(n,U,s,d),
        FamilyRef.get(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c)),c),
        Interpret.parent_or_self(n,m,c),
        parent_or_self_ast_eq(ast,root_fallback,c))
    case Arity.Middle{}: {==}
    case Arity.Last{}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      Equal.cong(Occurrence.At(ast),Vertex.Code<U>,d => Structural.head_at(n,U,s,d),
        FamilyRef.get(Occurrence.At(ast),FamilyRef.target(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c))),c),
        Interpret.target_or_self(n,m,c),
        target_or_self_ast_eq(ast,root_fallback,c))

def comm_translated_e(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    -U: Data, +s: Structural.Configuration<Core.entry_count(ast),U>,
    +c: Occurrence.At(ast),
    +hp: LocalId.ParentAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c),
    +hr: LocalId.ReferenceAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c),
    +e: Arity.TriangleEdge) ->
    {Interpret.ordinary_arrow(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s,c,
       ast_to_core_mapbox(ast,root_fallback,c,
         Family.MapBox{ShapeBindings.triangle_edge(
           Family.shape(Occurrence.At(ast),CompileFamily.row_at(ast,c)),
           LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),hp),
           LocalId.to_enabled(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c)))),hr),
           e)})) ==
     Interpret.ordinary_arrow(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s,c,
       Family.MapBox{ShapeBindings.triangle_edge(
         Core.row_shape(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),
         LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Core.row_parent(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c)),
           Equal.trans(Bool,
             FamilyRef.present(Occurrence.At(ast),Core.row_parent(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c)),
             FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),
             True{},
             Equal.cong(Family.Row<Occurrence.At(ast)>,Bool,r => FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),r)),
               Core.row_at(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),CompileFamily.row_at(ast,c),
               Core.erase_row_eq(ast,root_fallback,c)),
             hp)),
         LocalId.to_enabled(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c))),
           Equal.trans(Bool,
             ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c))),
             ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c)))),
             True{},
             Equal.cong(Family.Row<Occurrence.At(ast)>,Bool,r => ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),r))),
               Core.row_at(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),CompileFamily.row_at(ast,c),
               Core.erase_row_eq(ast,root_fallback,c)),
             hr)),
         e)}) : Arrow.Code<U>}:
  match e:
    case Arity.FirstArrow{}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      mapbox_ordinary_arrow_eq1(n,U,m,s,c,CompileFamily.row_at(ast,c),
        Equal.sym(Family.Row<Occurrence.At(ast)>,Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c)),
        Slots.HeadMap{LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),hp)})
    case Arity.SecondArrow{}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      mapbox_ordinary_arrow_eq1(n,U,m,s,c,CompileFamily.row_at(ast,c),
        Equal.sym(Family.Row<Occurrence.At(ast)>,Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c)),
        Slots.DereferenceMap{LocalId.to_enabled(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c)))),hr)})
    case Arity.DirectArrow{}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      mapbox_ordinary_arrow_eq1(n,U,m,s,c,CompileFamily.row_at(ast,c),
        Equal.sym(Family.Row<Occurrence.At(ast)>,Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c)),
        Slots.TargetMap{
          LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),hp),
          LocalId.to_enabled(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c)))),hr)})

def comm_translated_same(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    -U: Data, +s: Structural.Configuration<Core.entry_count(ast),U>,
    +c: Occurrence.At(ast),
    +hp: LocalId.ParentAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c),
    +hr: LocalId.ReferenceAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c)) ->
    Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>,
      Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,
        Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Vertex.Code<U>,Arrow.Code<U>,
        LocalBank.formula_at(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),
          LocalId.Commutation{c,hp,hr}),
        interpret_ast_code(ast,root_fallback,U,s)),
      Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,
        Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback))>,
        Vertex.Code<U>,Arrow.Code<U>,
        local_formula(Core.entry_count(ast),Core.erase_code(ast,root_fallback),
          ast_to_core_local_id(ast,root_fallback,LocalId.Commutation{c,hp,hr})),
        Interpret.interpret_code(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s))):
  ({==},
   (v => comm_translated_v(ast,root_fallback,U,s,c,hp,hr,v),
    e => comm_translated_e(ast,root_fallback,U,s,c,hp,hr,e)))

def key_translated_v(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    -U: Data, +s: Structural.Configuration<Core.entry_count(ast),U>,
    +c: Occurrence.At(ast),
    +hk: LocalId.SetAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c),
    +hp: LocalId.ParentAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c),
    +v: Arity.Fan<Index.At(2n)>) ->
    {Structural.head_at(Core.entry_count(ast),U,s,
       Canonical.vertex(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),c,
         Family.ClassBox{ShapeBindings.key_vertex(
           Family.shape(Occurrence.At(ast),CompileFamily.row_at(ast,c)),
           LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),hp),
           LocalId.set_reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c))),hk),
           v)})) ==
     Structural.head_at(Core.entry_count(ast),U,s,
       Canonical.vertex(Occurrence.At(ast),Core.core_root(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),
         Core.row_fn(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c,
         Family.ClassBox{ShapeBindings.key_vertex(
           Core.row_shape(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),
           LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Core.row_parent(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c)),
             Equal.trans(Bool,
               FamilyRef.present(Occurrence.At(ast),Core.row_parent(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c)),
               FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),
               True{},
               Equal.cong(Family.Row<Occurrence.At(ast)>,Bool,r => FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),r)),
                 Core.row_at(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),CompileFamily.row_at(ast,c),
                 Core.erase_row_eq(ast,root_fallback,c)),
               hp)),
           LocalId.set_reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c)),
             Equal.trans(Syntax.DeclKind,
               FamilyRef.kind(Occurrence.At(ast),Core.row_ref(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c)),
               FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c))),
               Syntax.ReferenceSet{},
               Equal.cong(Family.Row<Occurrence.At(ast)>,Syntax.DeclKind,r => FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),r)),
                 Core.row_at(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),CompileFamily.row_at(ast,c),
                 Core.erase_row_eq(ast,root_fallback,c)),
               hk)),
           v)})) : Vertex.Code<U>}:
  match v:
    case Arity.Center{}: {==}
    case Arity.Member{Index.ZeroIndex{}}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      Equal.cong(Occurrence.At(ast),Vertex.Code<U>,d => Structural.head_at(n,U,s,d),
        FamilyRef.get(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c)),c),
        Interpret.parent_or_self(n,m,c),
        parent_or_self_ast_eq(ast,root_fallback,c))
    case Arity.Member{Index.NextIndex{Index.ZeroIndex{}}}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      Equal.cong(Occurrence.At(ast),Vertex.Code<U>,d => Structural.head_at(n,U,s,d),
        FamilyRef.get(Occurrence.At(ast),FamilyRef.target(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c))),c),
        Interpret.target_or_self(n,m,c),
        target_or_self_ast_eq(ast,root_fallback,c))
    case Arity.Member{Index.NextIndex{Index.NextIndex{emp}}}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      Index.absurd({Structural.head_at(n,U,s,Canonical.vertex(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),c,Family.ClassBox{ShapeBindings.key_member(Family.shape(Occurrence.At(ast),CompileFamily.row_at(ast,c)),LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),hp),LocalId.set_reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c))),hk),Index.NextIndex{Index.NextIndex{emp}})})) == Structural.head_at(n,U,s,Canonical.vertex(Occurrence.At(ast),Core.core_root(n,m),Core.row_fn(n,m),c,Family.ClassBox{ShapeBindings.key_member(Core.row_shape(n,m,c),LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,c)),Equal.trans(Bool,FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,c)),FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),True{},Equal.cong(Family.Row<Occurrence.At(ast)>,Bool,r => FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),r)),Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c)),hp)),LocalId.set_reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(n,m,c)),Equal.trans(Syntax.DeclKind,FamilyRef.kind(Occurrence.At(ast),Core.row_ref(n,m,c)),FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c))),Syntax.ReferenceSet{},Equal.cong(Family.Row<Occurrence.At(ast)>,Syntax.DeclKind,r => FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),r)),Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c)),hk)),Index.NextIndex{Index.NextIndex{emp}})})) : Vertex.Code<U>},emp)

def key_translated_e(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    -U: Data, +s: Structural.Configuration<Core.entry_count(ast),U>,
    +c: Occurrence.At(ast),
    +hk: LocalId.SetAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c),
    +hp: LocalId.ParentAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c),
    +i: Index.At(2n)) ->
    {Interpret.ordinary_arrow(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s,c,
       ast_to_core_mapbox(ast,root_fallback,c,
         Family.MapBox{ShapeBindings.key_edge(
           Family.shape(Occurrence.At(ast),CompileFamily.row_at(ast,c)),
           LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),hp),
           LocalId.set_reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c))),hk),
           i)})) ==
     Interpret.ordinary_arrow(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s,c,
       Family.MapBox{ShapeBindings.key_edge(
         Core.row_shape(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),
         LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Core.row_parent(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c)),
           Equal.trans(Bool,
             FamilyRef.present(Occurrence.At(ast),Core.row_parent(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c)),
             FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),
             True{},
             Equal.cong(Family.Row<Occurrence.At(ast)>,Bool,r => FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),r)),
               Core.row_at(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),CompileFamily.row_at(ast,c),
               Core.erase_row_eq(ast,root_fallback,c)),
             hp)),
         LocalId.set_reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c)),
           Equal.trans(Syntax.DeclKind,
             FamilyRef.kind(Occurrence.At(ast),Core.row_ref(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c)),
             FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c))),
             Syntax.ReferenceSet{},
             Equal.cong(Family.Row<Occurrence.At(ast)>,Syntax.DeclKind,r => FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),r)),
               Core.row_at(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),CompileFamily.row_at(ast,c),
               Core.erase_row_eq(ast,root_fallback,c)),
             hk)),
         i)}) : Arrow.Code<U>}:
  match i:
    case Index.ZeroIndex{}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      mapbox_ordinary_arrow_eq1(n,U,m,s,c,CompileFamily.row_at(ast,c),
        Equal.sym(Family.Row<Occurrence.At(ast)>,Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c)),
        Slots.ParentMap{LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),hp)})
    case Index.NextIndex{Index.ZeroIndex{}}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      mapbox_ordinary_arrow_eq1(n,U,m,s,c,CompileFamily.row_at(ast,c),
        Equal.sym(Family.Row<Occurrence.At(ast)>,Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c)),
        Slots.DereferenceMap{LocalId.set_reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c))),hk)})
    case Index.NextIndex{Index.NextIndex{emp}}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      Index.absurd({Interpret.interpret_edge(n,U,m,s,ast_to_core_edge(ast,root_fallback,FamOcc.Ordinary{c,Family.MapBox{ShapeBindings.key_edge(Family.shape(Occurrence.At(ast),CompileFamily.row_at(ast,c)),LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),hp),LocalId.set_reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c))),hk),Index.NextIndex{Index.NextIndex{emp}})}})) == Interpret.interpret_edge(n,U,m,s,FamOcc.Ordinary{c,Family.MapBox{ShapeBindings.key_edge(Core.row_shape(n,m,c),LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,c)),Equal.trans(Bool,FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,c)),FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),True{},Equal.cong(Family.Row<Occurrence.At(ast)>,Bool,r => FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),r)),Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c)),hp)),LocalId.set_reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(n,m,c)),Equal.trans(Syntax.DeclKind,FamilyRef.kind(Occurrence.At(ast),Core.row_ref(n,m,c)),FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c))),Syntax.ReferenceSet{},Equal.cong(Family.Row<Occurrence.At(ast)>,Syntax.DeclKind,r => FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),r)),Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c)),hk)),Index.NextIndex{Index.NextIndex{emp}})}}) : Arrow.Code<U>},emp)

def key_translated_same(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    -U: Data, +s: Structural.Configuration<Core.entry_count(ast),U>,
    +c: Occurrence.At(ast),
    +hk: LocalId.SetAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c),
    +hp: LocalId.ParentAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c)) ->
    Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>,
      Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,
        Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Vertex.Code<U>,Arrow.Code<U>,
        LocalBank.formula_at(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),
          LocalId.LiteralKey{c,hk,hp}),
        interpret_ast_code(ast,root_fallback,U,s)),
      Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,
        Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback))>,
        Vertex.Code<U>,Arrow.Code<U>,
        local_formula(Core.entry_count(ast),Core.erase_code(ast,root_fallback),
          ast_to_core_local_id(ast,root_fallback,LocalId.LiteralKey{c,hk,hp})),
        Interpret.interpret_code(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s))):
  ({==},
   (v => key_translated_v(ast,root_fallback,U,s,c,hk,hp,v),
    i => key_translated_e(ast,root_fallback,U,s,c,hk,hp,i)))

# Direct Formula.Same between translated AST LocalId formula and translated Core LocalId formula.
def ast_core_local_translated_same(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    -U: Data, +s: Structural.Configuration<Core.entry_count(ast),U>,
    +id_ast: LocalId.LocalId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>) ->
    Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>,
      Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,
        Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Vertex.Code<U>,Arrow.Code<U>,
        LocalBank.formula_at(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),id_ast),
        interpret_ast_code(ast,root_fallback,U,s)),
      Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,
        Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback))>,
        Vertex.Code<U>,Arrow.Code<U>,
        local_formula(Core.entry_count(ast),Core.erase_code(ast,root_fallback),ast_to_core_local_id(ast,root_fallback,id_ast)),
        Interpret.interpret_code(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s))):
  match id_ast:
    case LocalId.SetValued{c,Family.MapBox{slot},ord}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      +r0: Occurrence.At(ast) = CompileFamily.root_at(ast,root_fallback)
      ({==},
       (v => Equal.cong(Occurrence.At(ast),Vertex.Code<U>,d => Structural.head_at(n,U,s,d),
               SchemaArrow.endpoint(Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
                 Roles.source_function(Occurrence.At(ast),Occurrence.At(ast),r0,ast_row_fn(ast),y => sl => Canonical.vertex(Occurrence.At(ast),r0,ast_row_fn(ast),y,sl)),
                 Roles.target_function(Occurrence.At(ast),Occurrence.At(ast),r0,ast_row_fn(ast),y => sl => Canonical.vertex(Occurrence.At(ast),r0,ast_row_fn(ast),y,sl)),
                 FamOcc.Ordinary{c,Family.MapBox{slot}},v),
               SchemaArrow.endpoint(Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),Core.core_family(n,m)>,
                 Roles.source_function(Occurrence.At(ast),Occurrence.At(ast),r0,Core.row_fn(n,m),y => sl => Canonical.vertex(Occurrence.At(ast),r0,Core.row_fn(n,m),y,sl)),
                 Roles.target_function(Occurrence.At(ast),Occurrence.At(ast),r0,Core.row_fn(n,m),y => sl => Canonical.vertex(Occurrence.At(ast),r0,Core.row_fn(n,m),y,sl)),
                 FamOcc.Ordinary{c,ast_to_core_mapbox(ast,root_fallback,c,Family.MapBox{slot})},v),
               ordinary_vertex_erase_eq(ast,root_fallback,c,slot,v)),
        u => {==}))
    case LocalId.Multiplicity{c,Family.MapBox{slot}}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      +erng: {LocalBank.map_range(Occurrence.At(ast),ast_row_fn(ast),c,Family.MapBox{slot}) ==
              LocalBank.map_range(Occurrence.At(ast),Core.row_fn(n,m),c,ast_to_core_mapbox(ast,root_fallback,c,Family.MapBox{slot})) : Builtin.Range} =
        Equal.sym(Builtin.Range,
          LocalBank.map_range(Occurrence.At(ast),Core.row_fn(n,m),c,ast_to_core_mapbox(ast,root_fallback,c,Family.MapBox{slot})),
          LocalBank.map_range(Occurrence.At(ast),ast_row_fn(ast),c,Family.MapBox{slot}),
          map_range_cast_eq(Occurrence.At(ast),CompileFamily.row_at(ast,c),Core.row_at(n,m,c),
            Equal.sym(Family.Row<Occurrence.At(ast)>,Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c)),
            slot))
      mult_translated_same(ast,root_fallback,U,s,c,slot,
        LocalBank.map_range(Occurrence.At(ast),ast_row_fn(ast),c,Family.MapBox{slot}),
        LocalBank.map_range(Occurrence.At(ast),Core.row_fn(n,m),c,ast_to_core_mapbox(ast,root_fallback,c,Family.MapBox{slot})),
        erng)
    case LocalId.Inclusion{c,FamOcc.SelectedBox{slot}}:
      ({==},(v => incl_translated_v(ast,root_fallback,U,s,c,slot,v),u => {==}))
    case LocalId.Inverse{c,hp}:
      inv_translated_same(ast,root_fallback,U,s,c,hp)
    case LocalId.Commutation{c,hp,hr}:
      comm_translated_same(ast,root_fallback,U,s,c,hp,hr)
    case LocalId.LiteralKey{c,hk,hp}:
      key_translated_same(ast,root_fallback,U,s,c,hk,hp)

def inv_rt_v(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    -U: Data, +s: Structural.Configuration<Core.entry_count(ast),U>,
    +c: Occurrence.At(ast),
    +hp1: LocalId.ParentAt(Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c),
    +hp2: LocalId.ParentAt(Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c),
    +v: Arity.Opposite) ->
    {Structural.head_at(Core.entry_count(ast),U,s,
       Canonical.vertex(Occurrence.At(ast),Core.core_root(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),
         Core.row_fn(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c,
         Family.ClassBox{ShapeBindings.inverse_vertex(
           Core.row_shape(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),
           LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Core.row_parent(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c)),hp1),
           v)})) ==
     Structural.head_at(Core.entry_count(ast),U,s,
       Canonical.vertex(Occurrence.At(ast),Core.core_root(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),
         Core.row_fn(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c,
         Family.ClassBox{ShapeBindings.inverse_vertex(
           Core.row_shape(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),
           LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Core.row_parent(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c)),hp2),
           v)})) : Vertex.Code<U>}:
  match v:
    case Arity.Left{}: {==}
    case Arity.Right{}: {==}

def inv_rt_e(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    -U: Data, +s: Structural.Configuration<Core.entry_count(ast),U>,
    +c: Occurrence.At(ast),
    +hp1: LocalId.ParentAt(Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c),
    +hp2: LocalId.ParentAt(Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c),
    +b: Bool) ->
    {Interpret.ordinary_arrow(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s,c,
       Family.MapBox{ShapeBindings.inverse_edge(
         Core.row_shape(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),
         LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Core.row_parent(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c)),hp1),
         b)}) ==
     Interpret.ordinary_arrow(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s,c,
       Family.MapBox{ShapeBindings.inverse_edge(
         Core.row_shape(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),
         LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Core.row_parent(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c)),hp2),
         b)}) : Arrow.Code<U>}:
  match b:
    case False{}: {==}
    case True{}: {==}

def comm_rt_v(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    -U: Data, +s: Structural.Configuration<Core.entry_count(ast),U>,
    +c: Occurrence.At(ast),
    +hp1: LocalId.ParentAt(Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c),
    +hr1: LocalId.ReferenceAt(Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c),
    +hp2: LocalId.ParentAt(Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c),
    +hr2: LocalId.ReferenceAt(Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c),
    +v: Arity.Triangle) ->
    {Structural.head_at(Core.entry_count(ast),U,s,
       Canonical.vertex(Occurrence.At(ast),Core.core_root(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),
         Core.row_fn(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c,
         Family.ClassBox{ShapeBindings.triangle_vertex(
           Core.row_shape(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),
           LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Core.row_parent(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c)),hp1),
           LocalId.to_enabled(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c))),hr1),
           v)})) ==
     Structural.head_at(Core.entry_count(ast),U,s,
       Canonical.vertex(Occurrence.At(ast),Core.core_root(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),
         Core.row_fn(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c,
         Family.ClassBox{ShapeBindings.triangle_vertex(
           Core.row_shape(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),
           LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Core.row_parent(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c)),hp2),
           LocalId.to_enabled(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c))),hr2),
           v)})) : Vertex.Code<U>}:
  match v:
    case Arity.First{}: {==}
    case Arity.Middle{}: {==}
    case Arity.Last{}: {==}

def comm_rt_e(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    -U: Data, +s: Structural.Configuration<Core.entry_count(ast),U>,
    +c: Occurrence.At(ast),
    +hp1: LocalId.ParentAt(Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c),
    +hr1: LocalId.ReferenceAt(Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c),
    +hp2: LocalId.ParentAt(Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c),
    +hr2: LocalId.ReferenceAt(Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c),
    +e: Arity.TriangleEdge) ->
    {Interpret.ordinary_arrow(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s,c,
       Family.MapBox{ShapeBindings.triangle_edge(
         Core.row_shape(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),
         LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Core.row_parent(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c)),hp1),
         LocalId.to_enabled(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c))),hr1),
         e)}) ==
     Interpret.ordinary_arrow(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s,c,
       Family.MapBox{ShapeBindings.triangle_edge(
         Core.row_shape(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),
         LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Core.row_parent(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c)),hp2),
         LocalId.to_enabled(ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c))),hr2),
         e)}) : Arrow.Code<U>}:
  match e:
    case Arity.FirstArrow{}: {==}
    case Arity.SecondArrow{}: {==}
    case Arity.DirectArrow{}: {==}

def key_rt_v(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    -U: Data, +s: Structural.Configuration<Core.entry_count(ast),U>,
    +c: Occurrence.At(ast),
    +hk1: LocalId.SetAt(Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c),
    +hp1: LocalId.ParentAt(Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c),
    +hk2: LocalId.SetAt(Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c),
    +hp2: LocalId.ParentAt(Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c),
    +v: Arity.Fan<Index.At(2n)>) ->
    {Structural.head_at(Core.entry_count(ast),U,s,
       Canonical.vertex(Occurrence.At(ast),Core.core_root(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),
         Core.row_fn(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c,
         Family.ClassBox{ShapeBindings.key_vertex(
           Core.row_shape(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),
           LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Core.row_parent(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c)),hp1),
           LocalId.set_reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c)),hk1),
           v)})) ==
     Structural.head_at(Core.entry_count(ast),U,s,
       Canonical.vertex(Occurrence.At(ast),Core.core_root(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),
         Core.row_fn(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c,
         Family.ClassBox{ShapeBindings.key_vertex(
           Core.row_shape(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),
           LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Core.row_parent(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c)),hp2),
           LocalId.set_reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c)),hk2),
           v)})) : Vertex.Code<U>}:
  match v:
    case Arity.Center{}: {==}
    case Arity.Member{Index.ZeroIndex{}}: {==}
    case Arity.Member{Index.NextIndex{Index.ZeroIndex{}}}: {==}
    case Arity.Member{Index.NextIndex{Index.NextIndex{emp}}}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      Index.absurd({Structural.head_at(n,U,s,Canonical.vertex(Occurrence.At(ast),Core.core_root(n,m),Core.row_fn(n,m),c,Family.ClassBox{ShapeBindings.key_member(Core.row_shape(n,m,c),LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,c)),hp1),LocalId.set_reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(n,m,c)),hk1),Index.NextIndex{Index.NextIndex{emp}})})) == Structural.head_at(n,U,s,Canonical.vertex(Occurrence.At(ast),Core.core_root(n,m),Core.row_fn(n,m),c,Family.ClassBox{ShapeBindings.key_member(Core.row_shape(n,m,c),LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,c)),hp2),LocalId.set_reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(n,m,c)),hk2),Index.NextIndex{Index.NextIndex{emp}})})) : Vertex.Code<U>},emp)

def key_rt_e(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    -U: Data, +s: Structural.Configuration<Core.entry_count(ast),U>,
    +c: Occurrence.At(ast),
    +hk1: LocalId.SetAt(Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c),
    +hp1: LocalId.ParentAt(Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c),
    +hk2: LocalId.SetAt(Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c),
    +hp2: LocalId.ParentAt(Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback)),c),
    +i: Index.At(2n)) ->
    {Interpret.ordinary_arrow(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s,c,
       Family.MapBox{ShapeBindings.key_edge(
         Core.row_shape(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),
         LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Core.row_parent(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c)),hp1),
         LocalId.set_reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c)),hk1),
         i)}) ==
     Interpret.ordinary_arrow(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s,c,
       Family.MapBox{ShapeBindings.key_edge(
         Core.row_shape(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c),
         LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Core.row_parent(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c)),hp2),
         LocalId.set_reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c)),hk2),
         i)}) : Arrow.Code<U>}:
  match i:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{Index.ZeroIndex{}}: {==}
    case Index.NextIndex{Index.NextIndex{emp}}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      Index.absurd({Interpret.ordinary_arrow(n,U,m,s,c,Family.MapBox{ShapeBindings.key_edge(Core.row_shape(n,m,c),LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,c)),hp1),LocalId.set_reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(n,m,c)),hk1),Index.NextIndex{Index.NextIndex{emp}})}) == Interpret.ordinary_arrow(n,U,m,s,c,Family.MapBox{ShapeBindings.key_edge(Core.row_shape(n,m,c),LocalId.to_enabled(FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,c)),hp2),LocalId.set_reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(n,m,c)),hk2),Index.NextIndex{Index.NextIndex{emp}})}) : Arrow.Code<U>},emp)

def core_roundtrip_translated_same(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    -U: Data, +s: Structural.Configuration<Core.entry_count(ast),U>,
    +id_core: LocalId.LocalId<Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback))>) ->
    Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>,
      Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,
        Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback))>,
        Vertex.Code<U>,Arrow.Code<U>,
        local_formula(Core.entry_count(ast),Core.erase_code(ast,root_fallback),
          ast_to_core_local_id(ast,root_fallback,core_to_ast_local_id(ast,root_fallback,id_core))),
        Interpret.interpret_code(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s)),
      Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,
        Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback))>,
        Vertex.Code<U>,Arrow.Code<U>,
        local_formula(Core.entry_count(ast),Core.erase_code(ast,root_fallback),id_core),
        Interpret.interpret_code(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s))):
  match id_core:
    case LocalId.SetValued{c,Family.MapBox{slot},ord}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      +emap: {ast_to_core_mapbox(ast,root_fallback,c,core_to_ast_mapbox(ast,root_fallback,c,Family.MapBox{slot})) == Family.MapBox{slot} :
          Family.MapBox<Occurrence.At(ast),Core.row_fn(n,m),c>} =
        mapbox_roundtrip_core(ast,root_fallback,c,Family.MapBox{slot})
      ({==},
       (v =>
          Equal.cong(Family.MapBox<Occurrence.At(ast),Core.row_fn(n,m),c>,Vertex.Code<U>,
            mp => Structural.head_at(n,U,s,
              SchemaArrow.endpoint(Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),Core.core_family(n,m)>,
                Roles.source_function(Occurrence.At(ast),Occurrence.At(ast),Core.core_root(n,m),Core.row_fn(n,m),
                  y => sl => Canonical.vertex(Occurrence.At(ast),Core.core_root(n,m),Core.row_fn(n,m),y,sl)),
                Roles.target_function(Occurrence.At(ast),Occurrence.At(ast),Core.core_root(n,m),Core.row_fn(n,m),
                  y => sl => Canonical.vertex(Occurrence.At(ast),Core.core_root(n,m),Core.row_fn(n,m),y,sl)),
                FamOcc.Ordinary{c,mp},v)),
            ast_to_core_mapbox(ast,root_fallback,c,core_to_ast_mapbox(ast,root_fallback,c,Family.MapBox{slot})),
            Family.MapBox{slot},emap),
        u =>
          Equal.cong(Family.MapBox<Occurrence.At(ast),Core.row_fn(n,m),c>,Arrow.Code<U>,
            mp => Interpret.ordinary_arrow(n,U,m,s,c,mp),
            ast_to_core_mapbox(ast,root_fallback,c,core_to_ast_mapbox(ast,root_fallback,c,Family.MapBox{slot})),
            Family.MapBox{slot},emap)))
    case LocalId.Multiplicity{c,map}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      formula_same_of_equal(Builtin.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>,
        Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,
          Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),Core.core_family(n,m)>,
          Vertex.Code<U>,Arrow.Code<U>,
          local_formula(n,m,LocalId.Multiplicity{c,ast_to_core_mapbox(ast,root_fallback,c,core_to_ast_mapbox(ast,root_fallback,c,map))}),
          Interpret.interpret_code(n,U,m,s)),
        Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,
          Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),Core.core_family(n,m)>,
          Vertex.Code<U>,Arrow.Code<U>,
          local_formula(n,m,LocalId.Multiplicity{c,map}),
          Interpret.interpret_code(n,U,m,s)),
        Equal.cong(Family.MapBox<Occurrence.At(ast),Core.row_fn(n,m),c>,
          Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>>,
          mp => Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,
            Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),Core.core_family(n,m)>,
            Vertex.Code<U>,Arrow.Code<U>,
            local_formula(n,m,LocalId.Multiplicity{c,mp}),
            Interpret.interpret_code(n,U,m,s)),
          ast_to_core_mapbox(ast,root_fallback,c,core_to_ast_mapbox(ast,root_fallback,c,map)),
          map,mapbox_roundtrip_core(ast,root_fallback,c,map)))
    case LocalId.Inclusion{c,sbox}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      formula_same_of_equal(Builtin.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>,
        Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,
          Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),Core.core_family(n,m)>,
          Vertex.Code<U>,Arrow.Code<U>,
          local_formula(n,m,LocalId.Inclusion{c,ast_to_core_selected(ast,root_fallback,c,core_to_ast_selected(ast,root_fallback,c,sbox))}),
          Interpret.interpret_code(n,U,m,s)),
        Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,
          Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),Core.core_family(n,m)>,
          Vertex.Code<U>,Arrow.Code<U>,
          local_formula(n,m,LocalId.Inclusion{c,sbox}),
          Interpret.interpret_code(n,U,m,s)),
        Equal.cong(FamOcc.SelectedBox<Occurrence.At(ast),Core.row_fn(n,m),c>,
          Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>>,
          sb => Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,
            Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),Core.core_family(n,m)>,
            Vertex.Code<U>,Arrow.Code<U>,
            local_formula(n,m,LocalId.Inclusion{c,sb}),
            Interpret.interpret_code(n,U,m,s)),
          ast_to_core_selected(ast,root_fallback,c,core_to_ast_selected(ast,root_fallback,c,sbox)),
          sbox,selected_roundtrip_core(ast,root_fallback,c,sbox)))
    case LocalId.Inverse{c,hp}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      +hp_rt: LocalId.ParentAt(Occurrence.At(ast),Core.core_family(n,m),c) =
        Equal.trans(Bool,FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,c)),FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),True{},Equal.cong(Family.Row<Occurrence.At(ast)>,Bool,r => FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),r)),Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c)),Equal.trans(Bool,FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,c)),True{},Equal.sym(Bool,FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,c)),FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),Equal.cong(Family.Row<Occurrence.At(ast)>,Bool,r => FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),r)),Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c))),hp))
      ({==},(v => inv_rt_v(ast,root_fallback,U,s,c,hp_rt,hp,v),b => inv_rt_e(ast,root_fallback,U,s,c,hp_rt,hp,b)))
    case LocalId.Commutation{c,hp,hr}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      +hp_rt: LocalId.ParentAt(Occurrence.At(ast),Core.core_family(n,m),c) =
        Equal.trans(Bool,FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,c)),FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),True{},Equal.cong(Family.Row<Occurrence.At(ast)>,Bool,r => FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),r)),Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c)),Equal.trans(Bool,FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,c)),True{},Equal.sym(Bool,FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,c)),FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),Equal.cong(Family.Row<Occurrence.At(ast)>,Bool,r => FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),r)),Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c))),hp))
      +hr_rt: LocalId.ReferenceAt(Occurrence.At(ast),Core.core_family(n,m),c) =
        Equal.trans(Bool,ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(n,m,c))),ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c)))),True{},Equal.cong(Family.Row<Occurrence.At(ast)>,Bool,r => ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),r))),Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c)),Equal.trans(Bool,ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c)))),ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(n,m,c))),True{},Equal.sym(Bool,ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Core.row_ref(n,m,c))),ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c)))),Equal.cong(Family.Row<Occurrence.At(ast)>,Bool,r => ShapeRoles.reference(FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),r))),Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c))),hr))
      ({==},(v => comm_rt_v(ast,root_fallback,U,s,c,hp_rt,hr_rt,hp,hr,v),e => comm_rt_e(ast,root_fallback,U,s,c,hp_rt,hr_rt,hp,hr,e)))
    case LocalId.LiteralKey{c,hk,hp}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      +hk_rt: LocalId.SetAt(Occurrence.At(ast),Core.core_family(n,m),c) =
        Equal.trans(Syntax.DeclKind,FamilyRef.kind(Occurrence.At(ast),Core.row_ref(n,m,c)),FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c))),Syntax.ReferenceSet{},Equal.cong(Family.Row<Occurrence.At(ast)>,Syntax.DeclKind,r => FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),r)),Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c)),Equal.trans(Syntax.DeclKind,FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c))),FamilyRef.kind(Occurrence.At(ast),Core.row_ref(n,m,c)),Syntax.ReferenceSet{},Equal.sym(Syntax.DeclKind,FamilyRef.kind(Occurrence.At(ast),Core.row_ref(n,m,c)),FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),CompileFamily.row_at(ast,c))),Equal.cong(Family.Row<Occurrence.At(ast)>,Syntax.DeclKind,r => FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),r)),Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c))),hk))
      +hp_rt: LocalId.ParentAt(Occurrence.At(ast),Core.core_family(n,m),c) =
        Equal.trans(Bool,FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,c)),FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),True{},Equal.cong(Family.Row<Occurrence.At(ast)>,Bool,r => FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),r)),Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c)),Equal.trans(Bool,FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,c)),True{},Equal.sym(Bool,FamilyRef.present(Occurrence.At(ast),Core.row_parent(n,m,c)),FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),CompileFamily.row_at(ast,c))),Equal.cong(Family.Row<Occurrence.At(ast)>,Bool,r => FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),r)),Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c))),hp))
      ({==},(v => key_rt_v(ast,root_fallback,U,s,c,hk_rt,hp_rt,hk,hp,v),i => key_rt_e(ast,root_fallback,U,s,c,hk_rt,hp_rt,hk,hp,i)))

def translated_formula_sat_to(-V: Data, -E: Data, -U: Data,
    +g: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>,
    +f: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,V,E>,
    sat: FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,V,E,
      Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),g,f)) ->
    FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
      Vertex.Code<U>,Arrow.Code<U>,Vertex.Code<U>,Arrow.Code<U>,
      Concrete.Meaning(U),Graph.identity(Vertex.Code<U>,Arrow.Code<U>),
      Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,V,E,Vertex.Code<U>,Arrow.Code<U>,f,g)):
  match f:
    case Formula.Formula{p,b}:
      +p: Builtin.Symbol = p
      +b: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E> = b
      Concrete.respects(U)(p,
        Graph.compose(Arity.vertices(p),Arity.edges(p),V,E,Vertex.Code<U>,Arrow.Code<U>,b,g),
        Graph.compose(Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>,Vertex.Code<U>,Arrow.Code<U>,
          Graph.compose(Arity.vertices(p),Arity.edges(p),V,E,Vertex.Code<U>,Arrow.Code<U>,b,g),
          Graph.identity(Vertex.Code<U>,Arrow.Code<U>)),
        Graph.sym(Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>,
          Graph.compose(Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>,Vertex.Code<U>,Arrow.Code<U>,
            Graph.compose(Arity.vertices(p),Arity.edges(p),V,E,Vertex.Code<U>,Arrow.Code<U>,b,g),
            Graph.identity(Vertex.Code<U>,Arrow.Code<U>)),
          Graph.compose(Arity.vertices(p),Arity.edges(p),V,E,Vertex.Code<U>,Arrow.Code<U>,b,g),
          Graph.identity_right(Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>,
            Graph.compose(Arity.vertices(p),Arity.edges(p),V,E,Vertex.Code<U>,Arrow.Code<U>,b,g))),
        sat)

def translated_formula_sat_of(-V: Data, -E: Data, -U: Data,
    +g: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>,
    +f: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,V,E>,
    sat: FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
      Vertex.Code<U>,Arrow.Code<U>,Vertex.Code<U>,Arrow.Code<U>,
      Concrete.Meaning(U),Graph.identity(Vertex.Code<U>,Arrow.Code<U>),
      Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,V,E,Vertex.Code<U>,Arrow.Code<U>,f,g))) ->
    FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,V,E,
      Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),g,f):
  match f:
    case Formula.Formula{p,b}:
      +p: Builtin.Symbol = p
      +b: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E> = b
      Concrete.respects(U)(p,
        Graph.compose(Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>,Vertex.Code<U>,Arrow.Code<U>,
          Graph.compose(Arity.vertices(p),Arity.edges(p),V,E,Vertex.Code<U>,Arrow.Code<U>,b,g),
          Graph.identity(Vertex.Code<U>,Arrow.Code<U>)),
        Graph.compose(Arity.vertices(p),Arity.edges(p),V,E,Vertex.Code<U>,Arrow.Code<U>,b,g),
        Graph.identity_right(Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>,
          Graph.compose(Arity.vertices(p),Arity.edges(p),V,E,Vertex.Code<U>,Arrow.Code<U>,b,g)),
        sat)

def translated_formula_live(-V: Data, -E: Data, -U: Data,
    +src_shape: Graph.Shape<V,E>,
    +g: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>,
    gv: Graph.Valid(V,E,Vertex.Code<U>,Arrow.Code<U>,src_shape,Binding.shape(U),g),
    +f: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,V,E>,
    fv: Formula.Valid(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,V,E,src_shape,f)) ->
    FormulaSatisfaction.Live(Builtin.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>,
      Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,V,E,Vertex.Code<U>,Arrow.Code<U>,f,g)):
  match f:
    case Formula.Formula{p,b}:
      +p: Builtin.Symbol = p
      +b: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E> = b
      Graph.realizes(Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>,
        Arity.shape(p),Binding.shape(U),
        Graph.compose(Arity.vertices(p),Arity.edges(p),V,E,Vertex.Code<U>,Arrow.Code<U>,b,g),
        Graph.valid_compose(Arity.vertices(p),Arity.edges(p),V,E,Vertex.Code<U>,Arrow.Code<U>,
          Arity.shape(p),src_shape,Binding.shape(U),b,g,fv,gv))

def embed_builtin_sat_to(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), +h: ConstraintFree(ast),
    -U: Data, +s: Structural.Configuration<Core.entry_count(ast),U>,
    +f: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
    sat: FormulaSatisfaction.At(Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,structural_meaning(ast,attachments,U),
      interpret_ast_code(ast,root_fallback,U,s),
      Compile.embed_builtin_formula(ast,root_fallback,attachments,f))) ->
    FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),
      interpret_ast_code(ast,root_fallback,U,s),f):
  match f:
    case Formula.Formula{p,b}:
      +p: Builtin.Symbol = p
      +b: Graph.Code<Arity.vertices(p),Arity.edges(p),
        Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>> = b
      Extension.recover_forward(CompileInput.ConstraintId<ast>,
        Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
        Vertex.Code<U>,Arrow.Code<U>,
        Concrete.Meaning(U),structural_extra_meaning(ast,attachments,U),
        Concrete.respects(U),p,
        Graph.compose(Arity.vertices(p),Arity.edges(p),
          Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Vertex.Code<U>,Arrow.Code<U>,b,interpret_ast_code(ast,root_fallback,U,s)),
        VocabMeaning.satisfies_forward(Compile.Symbols(ast),
          Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
          Extension.include(CompileInput.ConstraintId<ast>),
          Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Vertex.Code<U>,Arrow.Code<U>,
          Compile.vocabulary_code(ast,attachments),
          structural_meaning(ast,attachments,U),
          p,b,interpret_ast_code(ast,root_fallback,U,s),sat))

def embed_builtin_sat_of(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), +h: ConstraintFree(ast),
    -U: Data, +s: Structural.Configuration<Core.entry_count(ast),U>,
    +f: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
    sat: FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),
      interpret_ast_code(ast,root_fallback,U,s),f)) ->
    FormulaSatisfaction.At(Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,structural_meaning(ast,attachments,U),
      interpret_ast_code(ast,root_fallback,U,s),
      Compile.embed_builtin_formula(ast,root_fallback,attachments,f)):
  match f:
    case Formula.Formula{p,b}:
      +p: Builtin.Symbol = p
      +b: Graph.Code<Arity.vertices(p),Arity.edges(p),
        Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>> = b
      VocabMeaning.satisfies_backward(Compile.Symbols(ast),
        Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
        Extension.include(CompileInput.ConstraintId<ast>),
        Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Vertex.Code<U>,Arrow.Code<U>,
        Compile.vocabulary_code(ast,attachments),
        structural_meaning(ast,attachments,U),
        p,b,interpret_ast_code(ast,root_fallback,U,s),
        Extension.recover_backward(CompileInput.ConstraintId<ast>,
          Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
          Vertex.Code<U>,Arrow.Code<U>,
          Concrete.Meaning(U),structural_extra_meaning(ast,attachments,U),
          Concrete.respects(U),p,
          Graph.compose(Arity.vertices(p),Arity.edges(p),
            Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
            Vertex.Code<U>,Arrow.Code<U>,b,interpret_ast_code(ast,root_fallback,U,s)),
          sat))

def ast_to_core_edge_valid(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +e: FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>) ->
    Graph.EdgeAt(
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback))>,
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback)),
      LocalBank.graph(Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback))),
      ast_to_core_graph(ast,root_fallback),e):
  match e:
    case FamOcc.Ordinary{c,Family.MapBox{slot}}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      +r0: Occurrence.At(ast) = CompileFamily.root_at(ast,root_fallback)
      (FamOcc.Ordinary{c,ast_to_core_mapbox(ast,root_fallback,c,Family.MapBox{slot})},
       ({==},
        (Equal.sym(Occurrence.At(ast),
           SchemaArrow.endpoint(Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
             Roles.source_function(Occurrence.At(ast),Occurrence.At(ast),r0,ast_row_fn(ast),y => sl => Canonical.vertex(Occurrence.At(ast),r0,ast_row_fn(ast),y,sl)),
             Roles.target_function(Occurrence.At(ast),Occurrence.At(ast),r0,ast_row_fn(ast),y => sl => Canonical.vertex(Occurrence.At(ast),r0,ast_row_fn(ast),y,sl)),
             FamOcc.Ordinary{c,Family.MapBox{slot}},Arity.Source{}),
           SchemaArrow.endpoint(Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),Core.core_family(n,m)>,
             Roles.source_function(Occurrence.At(ast),Occurrence.At(ast),r0,Core.row_fn(n,m),y => sl => Canonical.vertex(Occurrence.At(ast),r0,Core.row_fn(n,m),y,sl)),
             Roles.target_function(Occurrence.At(ast),Occurrence.At(ast),r0,Core.row_fn(n,m),y => sl => Canonical.vertex(Occurrence.At(ast),r0,Core.row_fn(n,m),y,sl)),
             FamOcc.Ordinary{c,ast_to_core_mapbox(ast,root_fallback,c,Family.MapBox{slot})},Arity.Source{}),
           ordinary_vertex_erase_eq(ast,root_fallback,c,slot,Arity.Source{})),
         Equal.sym(Occurrence.At(ast),
           SchemaArrow.endpoint(Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
             Roles.source_function(Occurrence.At(ast),Occurrence.At(ast),r0,ast_row_fn(ast),y => sl => Canonical.vertex(Occurrence.At(ast),r0,ast_row_fn(ast),y,sl)),
             Roles.target_function(Occurrence.At(ast),Occurrence.At(ast),r0,ast_row_fn(ast),y => sl => Canonical.vertex(Occurrence.At(ast),r0,ast_row_fn(ast),y,sl)),
             FamOcc.Ordinary{c,Family.MapBox{slot}},Arity.Target{}),
           SchemaArrow.endpoint(Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),Core.core_family(n,m)>,
             Roles.source_function(Occurrence.At(ast),Occurrence.At(ast),r0,Core.row_fn(n,m),y => sl => Canonical.vertex(Occurrence.At(ast),r0,Core.row_fn(n,m),y,sl)),
             Roles.target_function(Occurrence.At(ast),Occurrence.At(ast),r0,Core.row_fn(n,m),y => sl => Canonical.vertex(Occurrence.At(ast),r0,Core.row_fn(n,m),y,sl)),
             FamOcc.Ordinary{c,ast_to_core_mapbox(ast,root_fallback,c,Family.MapBox{slot})},Arity.Target{}),
           ordinary_vertex_erase_eq(ast,root_fallback,c,slot,Arity.Target{})))))
    case FamOcc.Inclusion{c,FamOcc.SelectedBox{slot}}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      +esup: {Core.row_super(n,m,c) == Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)) : Maybe<&2,Occurrence.At(ast)>} =
        Equal.cong(Family.Row<Occurrence.At(ast)>,Maybe<&2,Occurrence.At(ast)>,
          Family.super(Occurrence.At(ast)),Core.row_at(n,m,c),CompileFamily.row_at(ast,c),Core.erase_row_eq(ast,root_fallback,c))
      (FamOcc.Inclusion{c,ast_to_core_selected(ast,root_fallback,c,FamOcc.SelectedBox{slot})},
       ({==},
        incl_src_dst_opt_eq(ast,root_fallback,c,
          Family.super(Occurrence.At(ast),CompileFamily.row_at(ast,c)),Core.row_super(n,m,c),esup,slot)))

def ast_to_core_graph_valid(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast)) ->
    Graph.Valid(
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback))>,
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback)),
      LocalBank.graph(Occurrence.At(ast),Core.core_family(Core.entry_count(ast),Core.erase_code(ast,root_fallback))),
      ast_to_core_graph(ast,root_fallback)):
  (c => (c,{==}),
   e => ast_to_core_edge_valid(ast,root_fallback,e))

def interpret_ast_graph_valid(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    -U: Data, +s: Structural.Configuration<Core.entry_count(ast),U>) ->
    Graph.Valid(
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback)),
      Binding.shape(U),
      interpret_ast_code(ast,root_fallback,U,s)):
  +n: Nat = Core.entry_count(ast)
  +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
  Graph.valid_compose(
    Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),Core.core_family(n,m)>,
    Vertex.Code<U>,Arrow.Code<U>,
    Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
      CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback)),
    LocalBank.graph(Occurrence.At(ast),Core.core_family(n,m)),
    Binding.shape(U),
    ast_to_core_graph(ast,root_fallback),
    Interpret.interpret_code(n,U,m,s),
    ast_to_core_graph_valid(ast,root_fallback),
    Interpret.interpret_graph_valid(n,U,m,s))

def ast_local_formula_valid(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +id_ast: LocalId.LocalId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>) ->
    Formula.Valid(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback)),
      LocalBank.formula_at(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),id_ast)):
  Bank.binding_observed(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,
    Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
      CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback)),
    LocalBank.formula_at(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),id_ast),
    LocalBank.admit_at(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),
      id_ast,CompileFamily.family_live(ast,root_fallback),Compile.role_endpoints(ast,root_fallback)))

# [proof->req~clafer-structural-satisfaction~1]
def compiled_bank_to(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +h: ConstraintFree(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>,
    model: CompiledIsModel(ast,root_fallback,hnodup,attachments,h,U,interpret_ast_code(ast,root_fallback,U,s))) ->
    LocalIsModel(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),
      Interpret.interpret_code(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s)):
  +n: Nat = Core.entry_count(ast)
  +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
  local_is_model_of_ids(n,U,m,Interpret.interpret_code(n,U,m,s),
    id_core =>
      +id_ast: LocalId.LocalId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)> =
        core_to_ast_local_id(ast,root_fallback,id_core)
      +f_ast: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,
        Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>> =
        LocalBank.formula_at(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),id_ast)
      +f_core_mid: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,
        Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),Core.core_family(n,m)>> =
        local_formula(n,m,ast_to_core_local_id(ast,root_fallback,id_ast))
      +f_core: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,
        Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),Core.core_family(n,m)>> =
        local_formula(n,m,id_core)
      +tf_ast: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>> =
        Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,
          Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Vertex.Code<U>,Arrow.Code<U>,f_ast,interpret_ast_code(ast,root_fallback,U,s))
      +tf_core: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>> =
        Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,
          Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),Core.core_family(n,m)>,
          Vertex.Code<U>,Arrow.Code<U>,f_core,Interpret.interpret_code(n,U,m,s))
      same12: Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>,tf_ast,tf_core) =
        FormulaEquality.trans(Builtin.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>,
          tf_ast,
          Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,
            Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),Core.core_family(n,m)>,
            Vertex.Code<U>,Arrow.Code<U>,f_core_mid,Interpret.interpret_code(n,U,m,s)),
          tf_core,
          ast_core_local_translated_same(ast,root_fallback,U,s,id_ast),
          core_roundtrip_translated_same(ast,root_fallback,U,s,id_core))
      translated_formula_sat_of(Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),Core.core_family(n,m)>,U,
        Interpret.interpret_code(n,U,m,s),f_core,
        FormulaSatisfaction.transport(Builtin.Symbol,Arity.vertices,Arity.edges,
          Vertex.Code<U>,Arrow.Code<U>,Vertex.Code<U>,Arrow.Code<U>,
          Concrete.Meaning(U),Concrete.respects(U),
          Graph.identity(Vertex.Code<U>,Arrow.Code<U>),
          tf_ast,tf_core,
          translated_formula_live(Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,U,
            Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
              CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback)),
            interpret_ast_code(ast,root_fallback,U,s),
            interpret_ast_graph_valid(ast,root_fallback,U,s),
            f_ast,ast_local_formula_valid(ast,root_fallback,id_ast)),
          same12,
          translated_formula_sat_to(Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,U,
            interpret_ast_code(ast,root_fallback,U,s),f_ast,
            embed_builtin_sat_to(ast,root_fallback,attachments,h,U,s,f_ast,
              compiled_holds_at(ast,root_fallback,hnodup,attachments,h,U,
                interpret_ast_code(ast,root_fallback,U,s),model,Inl{id_ast}))))))

def compiled_bank_of_at(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +h: ConstraintFree(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>,
    model: LocalIsModel(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),
      Interpret.interpret_code(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s)),
    +fid: Compile.FormulaId(ast,root_fallback)) ->
    FormulaSatisfaction.At(Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,structural_meaning(ast,attachments,U),
      interpret_ast_code(ast,root_fallback,U,s),
      Compile.formula_at(ast,root_fallback,hnodup,attachments,fid)):
  match fid:
    case Inr{q}:
      Index.absurd(
        FormulaSatisfaction.At(Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
          Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Vertex.Code<U>,Arrow.Code<U>,structural_meaning(ast,attachments,U),
          interpret_ast_code(ast,root_fallback,U,s),
          Compile.formula_at(ast,root_fallback,hnodup,attachments,Inr{q})),
        constraint_id_empty(ast,h,q))
    case Inl{id_ast}:
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      +id_core: LocalId.LocalId<Occurrence.At(ast),Core.core_family(n,m)> =
        ast_to_core_local_id(ast,root_fallback,id_ast)
      +f_ast: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,
        Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>> =
        LocalBank.formula_at(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),ast_row_fn(ast),id_ast)
      +f_core: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,
        Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),Core.core_family(n,m)>> =
        local_formula(n,m,id_core)
      +tf_ast: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>> =
        Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,
          Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Vertex.Code<U>,Arrow.Code<U>,f_ast,interpret_ast_code(ast,root_fallback,U,s))
      +tf_core: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>> =
        Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,
          Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),Core.core_family(n,m)>,
          Vertex.Code<U>,Arrow.Code<U>,f_core,Interpret.interpret_code(n,U,m,s))
      embed_builtin_sat_of(ast,root_fallback,attachments,h,U,s,f_ast,
        translated_formula_sat_of(Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,U,
          interpret_ast_code(ast,root_fallback,U,s),f_ast,
          FormulaSatisfaction.transport(Builtin.Symbol,Arity.vertices,Arity.edges,
            Vertex.Code<U>,Arrow.Code<U>,Vertex.Code<U>,Arrow.Code<U>,
            Concrete.Meaning(U),Concrete.respects(U),
            Graph.identity(Vertex.Code<U>,Arrow.Code<U>),
            tf_core,tf_ast,
            translated_formula_live(Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),Core.core_family(n,m)>,U,
              LocalBank.graph(Occurrence.At(ast),Core.core_family(n,m)),
              Interpret.interpret_code(n,U,m,s),
              Interpret.interpret_graph_valid(n,U,m,s),
              f_core,local_formula_valid(n,m,id_core)),
            FormulaEquality.sym(Builtin.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>,
              tf_ast,tf_core,ast_core_local_translated_same(ast,root_fallback,U,s,id_ast)),
            translated_formula_sat_to(Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),Core.core_family(n,m)>,U,
              Interpret.interpret_code(n,U,m,s),f_core,
              local_holds_at(n,U,m,Interpret.interpret_code(n,U,m,s),model,id_core)))))

# [proof->req~clafer-structural-satisfaction~1]
def compiled_bank_of(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +h: ConstraintFree(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>,
    model: LocalIsModel(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),
      Interpret.interpret_code(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s))) ->
    CompiledIsModel(ast,root_fallback,hnodup,attachments,h,U,interpret_ast_code(ast,root_fallback,U,s)):
  compiled_is_model_of_ids(ast,root_fallback,hnodup,attachments,h,U,
    interpret_ast_code(ast,root_fallback,U,s),
    fid => compiled_bank_of_at(ast,root_fallback,hnodup,attachments,h,U,s,model,fid))

# [impl->req~clafer-structural-satisfaction~1]
# [impl->req~clafer-effective-core~1]
def SatisfiesAST(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +h: ConstraintFree(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>) -> Type:
  Structural.Typed(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s) &
  (GlobalConditions(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s) &
   CompiledIsModel(ast,root_fallback,hnodup,attachments,h,U,interpret_ast_code(ast,root_fallback,U,s)))

def compiled_models_to_local_vec(+k: Nat,
    +ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +h: ConstraintFree(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>,
    cms: Structural.Copies(k,CompiledIsModel(ast,root_fallback,hnodup,attachments,h,U,interpret_ast_code(ast,root_fallback,U,s)))) ->
    Structural.Copies(k,LocalIsModel(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),
      Interpret.interpret_code(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s))):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cms:
        case (cm,rest):
          (compiled_bank_to(ast,root_fallback,hnodup,attachments,h,U,s,cm),
           compiled_models_to_local_vec(p,ast,root_fallback,hnodup,attachments,h,U,s,rest))

def sats_ast_to_typeds(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +h: ConstraintFree(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>,
    +k: Nat,
    sats: Structural.Copies(k,SatisfiesAST(ast,root_fallback,hnodup,attachments,h,U,s))) ->
    Structural.Copies(k,Structural.Typed(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s)):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match sats:
        case ((t,(g,cm)),rest):
          (t,sats_ast_to_typeds(ast,root_fallback,hnodup,attachments,h,U,s,p,rest))

def sats_ast_to_models(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +h: ConstraintFree(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>,
    +k: Nat,
    sats: Structural.Copies(k,SatisfiesAST(ast,root_fallback,hnodup,attachments,h,U,s))) ->
    Structural.Copies(k,LocalIsModel(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),
      Interpret.interpret_code(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s))):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match sats:
        case ((t,(g,cm)),rest):
          (compiled_bank_to(ast,root_fallback,hnodup,attachments,h,U,s,cm),
           sats_ast_to_models(ast,root_fallback,hnodup,attachments,h,U,s,p,rest))

# [proof->req~clafer-effective-core~1]
def erasure_correspondence_to(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    input: CompileInput.Input<ast>,
    +h: ConstraintFree(ast),
    +sup: Core.Supported<Core.entry_count(ast),Core.erase_code(ast,root_fallback)>,
    -U: Data, +s: Structural.Configuration<Core.entry_count(ast),U>,
    adms: Structural.Copies(8n,Structural.Admitted(Core.entry_count(ast),U,s)),
    bch: Interpret.BatchContainsHeads(Core.entry_count(ast),U,s),
    sat0: SatisfiesAST(ast,root_fallback,hnodup,attachments,h,U,s),
    sats_ts: Structural.Copies(5n,SatisfiesAST(ast,root_fallback,hnodup,attachments,h,U,s)),
    sats_ms: Structural.Copies(5n,SatisfiesAST(ast,root_fallback,hnodup,attachments,h,U,s)),
    sats_p1: Structural.Copies(6n,SatisfiesAST(ast,root_fallback,hnodup,attachments,h,U,s)),
    sats_p2: Structural.Copies(12n,Structural.Typed(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s)),
    sats_r1: Structural.Copies(6n,SatisfiesAST(ast,root_fallback,hnodup,attachments,h,U,s)),
    sats_r2: Structural.Copies(12n,Structural.Typed(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s))) ->
    Structural.StructuralSatisfies<Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s>:
  match sat0:
    case (t0,(g0,cm0)):
      +n: Nat = Core.entry_count(ast)
      +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
      +wf: Core.WellFormed<n,m> = Core.erase_well_formed(ast,root_fallback,input)
      structural_model_of(n,U,m,s,wf,sup,t0,g0,
        sats_ast_to_typeds(ast,root_fallback,hnodup,attachments,h,U,s,5n,sats_ts),
        sats_p2,
        sats_r2,
        adms,bch,
        sats_ast_to_models(ast,root_fallback,hnodup,attachments,h,U,s,5n,sats_ms),
        sats_ast_to_models(ast,root_fallback,hnodup,attachments,h,U,s,6n,sats_p1),
        sats_ast_to_models(ast,root_fallback,hnodup,attachments,h,U,s,6n,sats_r1))

def erasure_correspondence_of_step(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +h: ConstraintFree(ast), -U: Data,
    +s: Structural.Configuration<Core.entry_count(ast),U>,
    triple: Structural.Typed(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s) &
      (GlobalConditions(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s) &
       LocalIsModel(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),
         Interpret.interpret_code(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s)))) ->
    SatisfiesAST(ast,root_fallback,hnodup,attachments,h,U,s):
  match triple:
    case (t0,(g0,lm0)):
      (t0,(g0,compiled_bank_of(ast,root_fallback,hnodup,attachments,h,U,s,lm0)))

# [proof->req~clafer-effective-core~1]
def erasure_correspondence_of(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +h: ConstraintFree(ast),
    +sup: Core.Supported<Core.entry_count(ast),Core.erase_code(ast,root_fallback)>,
    -U: Data, +s: Structural.Configuration<Core.entry_count(ast),U>,
    adms: Structural.Copies(13n,Structural.Admitted(Core.entry_count(ast),U,s)),
    bch: Interpret.BatchContainsHeads(Core.entry_count(ast),U,s),
    bdt1: Interpret.BatchDerefTargets(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s),
    bdt2: Interpret.BatchDerefTargets(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s),
    sats: Structural.Copies(7n,Structural.StructuralSatisfies<Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s>)) ->
    SatisfiesAST(ast,root_fallback,hnodup,attachments,h,U,s):
  +n: Nat = Core.entry_count(ast)
  +m: Core.Core<n> = Core.erase_code(ast,root_fallback)
  erasure_correspondence_of_step(ast,root_fallback,hnodup,attachments,h,U,s,
    structural_model_to(n,U,m,s,sup,adms,bch,bdt1,bdt2,sats))

# RawConfiguration over DeclId & pullback by DeclId vector (Bridge.lean lines 293-307).
type DeclEntry<-W: Data> is Data:
  DeclEntry{+id: Context.DeclId, +val: W}

type DeclIdConfiguration<-U: Data> is Data:
  DeclIdConfiguration{
    +root: U,
    +default_head: Vertex.Code<U>,
    +default_pair: Vertex.Code<Pair.LinkPair<U,U>>,
    +heads: List<&2,DeclEntry<Vertex.Code<U>>>,
    +contains: List<&2,DeclEntry<Vertex.Code<Pair.LinkPair<U,U>>>>,
    +derefs: List<&2,DeclEntry<Vertex.Code<Pair.LinkPair<U,U>>>>
  }

def nat_eq(a: Nat, b: Nat) -> Bool:
  match a:
    case 0n:
      match b:
        case 0n: True{}
        case 1n+q: False{}
    case 1n+p:
      match b:
        case 0n: False{}
        case 1n+q: nat_eq(p,q)

def decl_id_eq(a: Context.DeclId, b: Context.DeclId) -> Bool:
  nat_eq(Context.decl_value(a),Context.decl_value(b))

def decl_table_pick(-W: Data, +hit: Bool, +val: W, +fallback: W) -> W:
  match hit:
    case True{}: val
    case False{}: fallback

def decl_table_lookup(-W: Data, +default_w: W,
    +entries: List<&2,DeclEntry<W>>, +id: Context.DeclId) -> W:
  match entries:
    case []: default_w
    case entry <> rest:
      match entry:
        case DeclEntry{k,v}:
          decl_table_pick(W,decl_id_eq(k,id),v,decl_table_lookup(W,default_w,rest,id))

def decl_table_vec(-W: Data, +default_w: W,
    +entries: List<&2,DeclEntry<W>>,
    +k: Nat, +ids: Finite.Vec(Context.DeclId,k)) -> Finite.Vec(W,k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match ids:
        case Finite.Cell{c,rest}:
          Finite.Cell{
            decl_table_lookup(W,default_w,entries,c),
            decl_table_vec(W,default_w,entries,p,rest)
          }

def pullback_decl_id(+n: Nat, -U: Data, +raw: DeclIdConfiguration<U>,
    +ids: Finite.Vec(Context.DeclId,n)) -> Structural.Configuration<n,U>:
  match raw:
    case DeclIdConfiguration{root,dh,dp,hs,cs,ds}:
      Structural.Configuration{
        root,
        decl_table_vec(Vertex.Code<U>,dh,hs,n,ids),
        decl_table_vec(Vertex.Code<Pair.LinkPair<U,U>>,dp,cs,n,ids),
        decl_table_vec(Vertex.Code<Pair.LinkPair<U,U>>,dp,ds,n,ids)
      }

type ErasedCore is Data:
  ErasedCore{+size: Nat, +core: Core.Core<size>}

def erased_size(e: ErasedCore) -> Nat:
  match e:
    case ErasedCore{n,m}: n

def erased_core(+e: ErasedCore) -> Core.Core<erased_size(e)>:
  match e:
    case ErasedCore{n,m}: m

def transport_erased_sat(-U: Data, +raw: DeclIdConfiguration<U>,
    +e1: ErasedCore, +e2: ErasedCore,
    he: {e1 == e2 : ErasedCore}) ->
    Structural.StructuralSatisfies<erased_size(e1),U,erased_core(e1),
      pullback_decl_id(erased_size(e1),U,raw,Core.core_ids(erased_size(e1),erased_core(e1)))> ->
    Structural.StructuralSatisfies<erased_size(e2),U,erased_core(e2),
      pullback_decl_id(erased_size(e2),U,raw,Core.core_ids(erased_size(e2),erased_core(e2)))>:
  %he : Structural.StructuralSatisfies<erased_size(e1),U,erased_core(e1),
      pullback_decl_id(erased_size(e1),U,raw,Core.core_ids(erased_size(e1),erased_core(e1)))> ->
    Structural.StructuralSatisfies<erased_size(_),U,erased_core(_),
      pullback_decl_id(erased_size(_),U,raw,Core.core_ids(erased_size(_),erased_core(_)))>
  sat => sat

def transport_erased_sat_k(+k: Nat, -U: Data, +raw: DeclIdConfiguration<U>,
    +e1: ErasedCore, +e2: ErasedCore,
    +he: {e1 == e2 : ErasedCore},
    sats: Structural.Copies(k,Structural.StructuralSatisfies<erased_size(e1),U,erased_core(e1),
      pullback_decl_id(erased_size(e1),U,raw,Core.core_ids(erased_size(e1),erased_core(e1)))>)) ->
    Structural.Copies(k,Structural.StructuralSatisfies<erased_size(e2),U,erased_core(e2),
      pullback_decl_id(erased_size(e2),U,raw,Core.core_ids(erased_size(e2),erased_core(e2)))>):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match sats:
        case (s1,rest):
          (transport_erased_sat(U,raw,e1,e2,he)(s1),
           transport_erased_sat_k(p,U,raw,e1,e2,he,rest))

# [proof->req~clafer-effective-core~1]
def equal_erasure_satisfaction_to(
    +a: Traversal.AST, +rf_a: Occurrence.At(a),
    +hnodup_a: {Lookup.is_nodup_ids(Traversal.ast_entries(a)) == True{} : Bool},
    +att_a: CompileInput.Attachments(a),
    +ha: ConstraintFree(a),
    +sa: Core.Supported<Core.entry_count(a),Core.erase_code(a,rf_a)>,
    +b: Traversal.AST, +rf_b: Occurrence.At(b),
    +hnodup_b: {Lookup.is_nodup_ids(Traversal.ast_entries(b)) == True{} : Bool},
    +att_b: CompileInput.Attachments(b),
    +hb: ConstraintFree(b),
    +sb: Core.Supported<Core.entry_count(b),Core.erase_code(b,rf_b)>,
    +he: {ErasedCore{Core.entry_count(a),Core.erase_code(a,rf_a)} ==
          ErasedCore{Core.entry_count(b),Core.erase_code(b,rf_b)} : ErasedCore},
    -U: Data, +raw: DeclIdConfiguration<U>,
    adms_b: Structural.Copies(13n,Structural.Admitted(Core.entry_count(b),U,
      pullback_decl_id(Core.entry_count(b),U,raw,
        Core.core_ids(Core.entry_count(b),Core.erase_code(b,rf_b))))),
    bch_b: Interpret.BatchContainsHeads(Core.entry_count(b),U,
      pullback_decl_id(Core.entry_count(b),U,raw,
        Core.core_ids(Core.entry_count(b),Core.erase_code(b,rf_b)))),
    bdt1_b: Interpret.BatchDerefTargets(Core.entry_count(b),U,Core.erase_code(b,rf_b),
      pullback_decl_id(Core.entry_count(b),U,raw,
        Core.core_ids(Core.entry_count(b),Core.erase_code(b,rf_b)))),
    bdt2_b: Interpret.BatchDerefTargets(Core.entry_count(b),U,Core.erase_code(b,rf_b),
      pullback_decl_id(Core.entry_count(b),U,raw,
        Core.core_ids(Core.entry_count(b),Core.erase_code(b,rf_b)))),
    sats_a_core: Structural.Copies(7n,Structural.StructuralSatisfies<Core.entry_count(a),U,Core.erase_code(a,rf_a),
      pullback_decl_id(Core.entry_count(a),U,raw,
        Core.core_ids(Core.entry_count(a),Core.erase_code(a,rf_a)))>)) ->
    SatisfiesAST(b,rf_b,hnodup_b,att_b,hb,U,
      pullback_decl_id(Core.entry_count(b),U,raw,
        Core.core_ids(Core.entry_count(b),Core.erase_code(b,rf_b)))):
  erasure_correspondence_of(b,rf_b,hnodup_b,att_b,hb,sb,U,
    pullback_decl_id(Core.entry_count(b),U,raw,
      Core.core_ids(Core.entry_count(b),Core.erase_code(b,rf_b))),
    adms_b,bch_b,bdt1_b,bdt2_b,
    transport_erased_sat_k(7n,U,raw,
      ErasedCore{Core.entry_count(a),Core.erase_code(a,rf_a)},
      ErasedCore{Core.entry_count(b),Core.erase_code(b,rf_b)},
      he,sats_a_core))

# [proof->req~clafer-effective-core~1]
def equal_erasure_satisfaction_of(
    +a: Traversal.AST, +rf_a: Occurrence.At(a),
    +hnodup_a: {Lookup.is_nodup_ids(Traversal.ast_entries(a)) == True{} : Bool},
    +att_a: CompileInput.Attachments(a),
    +ha: ConstraintFree(a),
    +sa: Core.Supported<Core.entry_count(a),Core.erase_code(a,rf_a)>,
    +b: Traversal.AST, +rf_b: Occurrence.At(b),
    +hnodup_b: {Lookup.is_nodup_ids(Traversal.ast_entries(b)) == True{} : Bool},
    +att_b: CompileInput.Attachments(b),
    +hb: ConstraintFree(b),
    +sb: Core.Supported<Core.entry_count(b),Core.erase_code(b,rf_b)>,
    +he: {ErasedCore{Core.entry_count(a),Core.erase_code(a,rf_a)} ==
          ErasedCore{Core.entry_count(b),Core.erase_code(b,rf_b)} : ErasedCore},
    -U: Data, +raw: DeclIdConfiguration<U>,
    adms_a: Structural.Copies(13n,Structural.Admitted(Core.entry_count(a),U,
      pullback_decl_id(Core.entry_count(a),U,raw,
        Core.core_ids(Core.entry_count(a),Core.erase_code(a,rf_a))))),
    bch_a: Interpret.BatchContainsHeads(Core.entry_count(a),U,
      pullback_decl_id(Core.entry_count(a),U,raw,
        Core.core_ids(Core.entry_count(a),Core.erase_code(a,rf_a)))),
    bdt1_a: Interpret.BatchDerefTargets(Core.entry_count(a),U,Core.erase_code(a,rf_a),
      pullback_decl_id(Core.entry_count(a),U,raw,
        Core.core_ids(Core.entry_count(a),Core.erase_code(a,rf_a)))),
    bdt2_a: Interpret.BatchDerefTargets(Core.entry_count(a),U,Core.erase_code(a,rf_a),
      pullback_decl_id(Core.entry_count(a),U,raw,
        Core.core_ids(Core.entry_count(a),Core.erase_code(a,rf_a)))),
    sats_b_core: Structural.Copies(7n,Structural.StructuralSatisfies<Core.entry_count(b),U,Core.erase_code(b,rf_b),
      pullback_decl_id(Core.entry_count(b),U,raw,
        Core.core_ids(Core.entry_count(b),Core.erase_code(b,rf_b)))>)) ->
    SatisfiesAST(a,rf_a,hnodup_a,att_a,ha,U,
      pullback_decl_id(Core.entry_count(a),U,raw,
        Core.core_ids(Core.entry_count(a),Core.erase_code(a,rf_a)))):
  equal_erasure_satisfaction_to(
    b,rf_b,hnodup_b,att_b,hb,sb,
    a,rf_a,hnodup_a,att_a,ha,sa,
    Equal.sym(ErasedCore,
      ErasedCore{Core.entry_count(a),Core.erase_code(a,rf_a)},
      ErasedCore{Core.entry_count(b),Core.erase_code(b,rf_b)},
      he),
    U,raw,
    adms_a,bch_a,bdt1_a,bdt2_a,sats_b_core)

