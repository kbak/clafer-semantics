module

public import FormalCD.BendTaggedExtents
public import FormalCD.BendMetamodelShape

/-! Canonical Figure 21c spans and the admitted full reification binding.
SoSyM §6.1.3, Appendix 2 Definition 8 and Appendix 1 span semantics.
Original source objects and arity arrows remain link identities. The model uses
independent mathematical universes and the established exact formula/image
presentations. It is not a verified translation of native Bend source. -/

@[expose] public section
universe v e f s p h av ae l a b
namespace FormalCD.BendRealizationArrows
open CategoryTheory DPGraph DPGraph.Predicates BendAmbientGraph BendReferentImage Metamodel
open BendTaggedExtents

variable {Voc : Vocabulary.{s,av,ae}} {R : Registry.{p}}
  (D : CDOver.{s,av,ae,p,v,e} Voc R) {F : Type f} {H : Type h}
  (bank : F ≃ Metamodel.Realization.Declared D) (image : Image R.Id BendName.Name H)

abbrev C := Carrier (F := F) (S := Voc.signature.Symbol) (H := H)
  (BendStructure.Registry.encode R) D.predefined (fun e : ArrowData D.carrier => D.mode e.2.2)
abbrev object := vertex (F := F) (S := Voc.signature.Symbol)
  (BendStructure.Registry.encode R) D.predefined (fun e : ArrowData D.carrier => D.mode e.2.2) image

def put (n : Node) : C (F := F) (H := H) D n → SourceAmbient (F := F) (H := H) D :=
  embed (BendStructure.Registry.encode R) D.predefined (fun e : ArrowData D.carrier => D.mode e.2.2) image n

theorem kindPredef {test : PredefinedKind → Bool} {x : D.carrier}
    (hx : kindAt R.kind test (D.predefined x) = true) : annotated (D.predefined x) = true := by
  cases hp : D.predefined x <;> simp_all [kindAt,annotated]

def chosen (a : Option R.Id) (ha : annotated a = true) : R.Id :=
  match a with
  | some i => i
  | none => by simp [annotated] at ha

theorem chosen_some (a : Option R.Id) (ha : annotated a = true) : a = some (chosen a ha) := by
  cases a with
  | none => exact Bool.noConfusion ha
  | some i => rfl

def function {A : Type a} {B : Type b} (action : A → B) : Span.{a,b,max a l} A B where
  Link := ULift.{l} A
  source x := x.down
  target x := action x.down

-- [impl->req~formalcd-metamodel-realization~1]
def spans : {a b : Node} → Edge a b → Span.{_,_,max p s av ae v e f h} (C (F := F) (H := H) D a) (C (F := F) (H := H) D b)
  | _,_,.classIn => function.{max av ae,_,_} (fun x => ⟨Sum.inl x.down⟩)
  | _,_,.mapIn => function.{max av ae,_,_} (fun x => ⟨Sum.inr x.down⟩)
  | _,_,.inclIn => function.{max av ae,_,_} (fun x => ⟨x.down.val⟩)
  | _,_,.predefIn => function.{max av ae,_,_} (fun x => ⟨x.down.val⟩)
  | _,_,.singIn => function.{max av ae,_,_} (fun x => ⟨⟨x.down.val,kindPredef D x.down.property⟩⟩)
  | _,_,.domIn => function.{max av ae,_,_} (fun x => ⟨⟨x.down.val,kindPredef D x.down.property⟩⟩)
  | _,_,.predefStrIn => function.{max av ae,_,_} (fun x => ⟨image.referent x.down⟩)
  | _,_,.name => function.{max av ae,_,_} (fun x => ⟨BendName.encode (match x.down with
      | .inl v => D.className v
      | .inr e => D.mapName e.2.2)⟩)
  | _,_,.predefName => function.{max av ae,_,_} (fun x => ⟨image.label (chosen (D.predefined x.down.val) x.down.property)⟩)
  | _,_,.so => function.{max av ae,_,_} (fun x => ⟨x.down.1⟩)
  | _,_,.ta => function.{max av ae,_,_} (fun x => ⟨x.down.2.1⟩)
  | _,_,.pred => function.{max av ae,_,_} (fun x => ⟨(bank x.down).val.symbol⟩)
  | _,_,.args =>
    { Link := ULift.{max p s av ae v e f h} (Σ x : F, ArrowData (Voc.signature.arity (bank x).val.symbol))
      source l := ⟨l.down.1⟩
      target l := ⟨(Candidate.ofFormula (bank l.down.1).val).argument l.down.2⟩ }

-- [impl->req~setmap-semantic-graph~1]
def descriptor {a b : Node} (edge : Edge a b) : Arrow.{_,max av ae} (SourceAmbient (F := F) (H := H) D) where
  source := object D image a
  target := object D image b
  Support := (spans D bank image edge).Link
  Identity := (spans D bank image edge).Link
  sourceMap x := ⟨(spans D bank image edge).source x⟩
  targetMap x := ⟨(spans D bank image edge).target x⟩
  keyMap := id

-- [proof->req~setmap-semantic-graph~1]
theorem descriptor_valid (valid : image.Valid (BendStructure.Registry.encode R).name)
    {a b : Node} (edge : Edge a b) : (descriptor D bank image edge).Valid where
  source_valid := vertex_valid _ _ _ _ valid a
  target_valid := vertex_valid _ _ _ _ valid b
  source_respects _ _ same := congrArg (descriptor D bank image edge).raw.source same
  target_respects _ _ same := congrArg (descriptor D bank image edge).raw.target same

-- Every original occurrence, rather than its endpoint pair, is its identity key.
-- [proof->req~span-representation~1]
theorem original_links {a b : Node} (edge : Edge a b)
    (valid : image.Valid (BendStructure.Registry.encode R).name)
    (x y : (spans D bank image edge).Link) :
    ((descriptor D bank image edge).presentation (descriptor_valid D bank image valid edge)).present ⟨x⟩ =
      ((descriptor D bank image edge).presentation (descriptor_valid D bank image valid edge)).present ⟨y⟩ ↔ x = y := by
  rw [Arrow.head_equality]
  exact ⟨fun same => congrArg Box.value same,fun same => by cases same; rfl⟩

-- Exact vertex extents give a bijection of carrier objects, without a finite-domain hypothesis.
-- [proof->req~formalcd-metamodel-realization~1]
noncomputable def objects (valid : image.Valid (BendStructure.Registry.encode R).name) (n : Node) :
    C (F := F) (H := H) D n ≃ Metamodel.Realization.extent D n :=
  Equiv.ofBijective (fun x => ⟨toOriginal D bank (put D image n x),
    (source_extents D bank image valid n _).mp ⟨⟨x⟩,rfl⟩⟩) (by
      constructor
      · intro x y same
        apply embed_injective _ _ _ _ valid n
        exact (ambientEquiv D bank).injective (congrArg Subtype.val same)
      · intro x
        have hx := (source_extents D bank image valid n ((ambientEquiv D bank).symm x.val)).mpr (by simpa only [Equiv.apply_symm_apply] using x.property)
        obtain ⟨⟨y⟩,hy⟩ := hx
        exact ⟨y,Subtype.ext (by change ambientEquiv D bank (put D image n y) = x.val; change put D image n y = (ambientEquiv D bank).symm x.val at hy; rw [hy]; exact (ambientEquiv D bank).apply_symm_apply x.val)⟩)

@[simp] theorem objects_value (valid : image.Valid (BendStructure.Registry.encode R).name) (n : Node) (x : C (F := F) (H := H) D n) :
    (objects D bank image valid n x).val = toOriginal D bank (put D image n x) := rfl

def IsInclusion : {a b : Node} → Edge a b → Prop
  | _,_,.classIn | _,_,.mapIn | _,_,.inclIn | _,_,.predefIn | _,_,.singIn | _,_,.domIn | _,_,.predefStrIn => True
  | _,_,_ => False

-- [proof->req~formalcd-metamodel-realization~1]
theorem inclusion_identity {a b : Node} (edge : Edge a b) (inc : IsInclusion edge)
    (x : (spans D bank image edge).Link) :
    put D image a ((spans D bank image edge).source x) = put D image b ((spans D bank image edge).target x) := by
  cases edge <;> first | contradiction | rfl

-- [impl->req~formalcd-metamodel-realization~1]
def rawAmbient {a b : Node} (edge : Edge a b) : Span (Metamodel.Realization.Ambient D) (Metamodel.Realization.Ambient D) where
  Link := (spans D bank image edge).Link
  source x := toOriginal D bank (put D image a ((spans D bank image edge).source x))
  target x := toOriginal D bank (put D image b ((spans D bank image edge).target x))

noncomputable def ordinary {a b : Node} (edge : Edge a b) := Arrow.ambient ((Metamodel.Realization.encode D).map edge)

-- Explicit link equivalences will preserve both endpoints below.
noncomputable def links (valid : image.Valid (BendStructure.Registry.encode R).name) :
    {a b : Node} → (edge : Edge a b) → (rawAmbient D bank image edge).Link ≃ (ordinary D edge).Link
  | _,_,.args => by
      exact Equiv.ulift.trans ((Equiv.sigmaCongrLeft (β := fun d : Metamodel.Realization.Declared D => ArrowData (Voc.signature.arity d.val.symbol)) bank).trans
        (Equiv.sigmaCongrLeft (β := fun d : Metamodel.Realization.Declared D => ArrowData (Voc.signature.arity d.val.symbol)) (Metamodel.Realization.formulas D).symm).symm)
  | _,_,.classIn => Equiv.ulift.trans (objects D bank image valid .class)
  | _,_,.mapIn => Equiv.ulift.trans (objects D bank image valid .map)
  | _,_,.inclIn => Equiv.ulift.trans (objects D bank image valid .incl)
  | _,_,.predefIn => Equiv.ulift.trans (objects D bank image valid .predef)
  | _,_,.singIn => Equiv.ulift.trans (objects D bank image valid .sing)
  | _,_,.domIn => Equiv.ulift.trans (objects D bank image valid .dom)
  | _,_,.predefStrIn => Equiv.ulift.trans (objects D bank image valid .predefStr)
  | _,_,.name => Equiv.ulift.trans (objects D bank image valid .classifier)
  | _,_,.predefName => Equiv.ulift.trans (objects D bank image valid .predef)
  | _,_,.so => Equiv.ulift.trans (objects D bank image valid .map)
  | _,_,.ta => Equiv.ulift.trans (objects D bank image valid .map)
  | _,_,.pred => Equiv.ulift.trans (objects D bank image valid .formula)

-- [proof->req~span-representation~1]
theorem links_source (valid : image.Valid (BendStructure.Registry.encode R).name)
    {a b : Node} (edge : Edge a b) (x : (rawAmbient D bank image edge).Link) :
    (ordinary D edge).source (links D bank image valid edge x) = (rawAmbient D bank image edge).source x := by
  cases edge <;> rfl

-- [proof->req~span-representation~1]
theorem links_target (valid : image.Valid (BendStructure.Registry.encode R).name)
    {a b : Node} (edge : Edge a b) (x : (rawAmbient D bank image edge).Link) :
    (ordinary D edge).target (links D bank image valid edge x) = (rawAmbient D bank image edge).target x := by
  cases edge <;> try rfl
  case name =>
    rcases x with ⟨⟨x⟩⟩
    cases x with
    | inl v =>
      change Metamodel.Realization.Ambient.text (D.className v) = Metamodel.Realization.Ambient.text (BendName.decode (BendName.encode (D.className v)))
      rw [BendName.decode_encode]
    | inr e =>
      change Metamodel.Realization.Ambient.text (D.mapName e.2.2) = Metamodel.Realization.Ambient.text (BendName.decode (BendName.encode (D.mapName e.2.2)))
      rw [BendName.decode_encode]
  case predefName =>
    change Metamodel.Realization.Ambient.text (D.className x.down.down.val) =
      Metamodel.Realization.Ambient.text (BendName.decode (image.referent (image.label (chosen (D.predefined x.down.down.val) x.down.down.property))))
    rw [valid.factor]
    simp only [BendStructure.Registry.encode,BendName.decode_encode]
    exact congrArg Metamodel.Realization.Ambient.text (D.wellFormed.predefined_name _ _ (chosen_some _ _))
  case so =>
    change ((Metamodel.Realization.vertices D) ((Metamodel.Realization.arrows D).symm (objects D bank image valid .map x.down)).1).val = _
    have hx : objects D bank image valid .map x.down = Metamodel.Realization.arrows D x.down.down := Subtype.ext rfl
    rw [hx,Equiv.symm_apply_apply]
    rfl
  case ta =>
    change ((Metamodel.Realization.vertices D) ((Metamodel.Realization.arrows D).symm (objects D bank image valid .map x.down)).2.1).val = _
    have hx : objects D bank image valid .map x.down = Metamodel.Realization.arrows D x.down.down := Subtype.ext rfl
    rw [hx,Equiv.symm_apply_apply]
    rfl
  case pred =>
    change ((Metamodel.Realization.symbols D) ((Metamodel.Realization.formulas D).symm (objects D bank image valid .formula x.down)).val.symbol).val = _
    have hx : objects D bank image valid .formula x.down = Metamodel.Realization.formulas D (bank x.down.down) := Subtype.ext rfl
    rw [hx,Equiv.symm_apply_apply]
    rfl
  case args =>
    have transported (d z : Metamodel.Realization.Declared D) (same : d = z)
        (i : ArrowData (Voc.signature.arity d.val.symbol)) :
        (Candidate.ofFormula z.val).argument (same ▸ i) = (Candidate.ofFormula d.val).argument i := by
      cases same
      rfl
    change Metamodel.Realization.Ambient.arrow
      ((Candidate.ofFormula ((Metamodel.Realization.formulas D).symm (Metamodel.Realization.formulas D (bank x.down.1))).val).argument
        ((Equiv.symm_apply_apply (Metamodel.Realization.formulas D) (bank x.down.1)).symm ▸ x.down.2)) = _
    exact congrArg Metamodel.Realization.Ambient.arrow (transported _ _ _ _)

-- [proof->req~formalcd-metamodel-realization~1]
noncomputable def spanIso (valid : image.Valid (BendStructure.Registry.encode R).name)
    {a b : Node} (edge : Edge a b) : Span.Iso (rawAmbient D bank image edge) (ordinary D edge) :=
  ⟨links D bank image valid edge,links_source D bank image valid edge,links_target D bank image valid edge⟩

-- The actual semantic descriptor decoder retains these same original links.
noncomputable def decodedAmbient (valid : image.Valid (BendStructure.Registry.encode R).name)
    {a b : Node} (edge : Edge a b) : Span (Metamodel.Realization.Ambient D) (Metamodel.Realization.Ambient D) where
  Link := ((descriptor D bank image edge).decode (descriptor_valid D bank image valid edge)).Link
  source x := toOriginal D bank (((descriptor D bank image edge).decode (descriptor_valid D bank image valid edge)).source x).val
  target x := toOriginal D bank (((descriptor D bank image edge).decode (descriptor_valid D bank image valid edge)).target x).val

-- [proof->req~span-representation~1]
noncomputable def presentationIso (valid : image.Valid (BendStructure.Registry.encode R).name)
    {a b : Node} (edge : Edge a b) : Span.Iso (decodedAmbient D bank image valid edge) (rawAmbient D bank image edge) where
  equiv :=
    { toFun x := x.val.value
      invFun x := ((descriptor D bank image edge).presentation (descriptor_valid D bank image valid edge)).present ⟨x⟩
      left_inv _ := Subtype.ext rfl
      right_inv _ := rfl }
  source_eq x := by
    obtain ⟨x,rfl⟩ := ((descriptor D bank image edge).presentation (descriptor_valid D bank image valid edge)).present_surjective x
    exact congrArg (toOriginal D bank) ((descriptor D bank image edge).source_action (descriptor_valid D bank image valid edge) x).symm
  target_eq x := by
    obtain ⟨x,rfl⟩ := ((descriptor D bank image edge).presentation (descriptor_valid D bank image valid edge)).present_surjective x
    exact congrArg (toOriginal D bank) ((descriptor D bank image edge).target_action (descriptor_valid D bank image valid edge) x).symm

-- [proof->req~formalcd-metamodel-realization~1]
noncomputable def encodingIso (valid : image.Valid (BendStructure.Registry.encode R).name)
    {a b : Node} (edge : Edge a b) : Span.Iso (decodedAmbient D bank image valid edge) (ordinary D edge) :=
  (presentationIso D bank image valid edge).trans (spanIso D bank image valid edge)

-- [impl->req~formalcd-metamodel-realization~1]
def code : BendMorphism.Code BendMetamodelShape.shape (rawGraph.{_,max av ae} (SourceAmbient (F := F) (H := H) D)) where
  vertex := object D image
  edge e := descriptor D bank image (BendMetamodelShape.shapeEquiv.edge e).2.2

-- [proof->req~dpgraph-core~1]
theorem incidence : (code D bank image).Valid := by
  constructor <;> intro e <;> cases e <;> rfl

-- [impl->req~formalcd-metamodel-realization~1]
def binding (valid : image.Valid (BendStructure.Registry.encode R).name) :
    Binding.{_,max av ae} BendMetamodelShape.shape (SourceAmbient (F := F) (H := H) D) where
  map := ⟨code D bank image,incidence D bank image⟩
  admitted := ⟨fun n => vertex_valid _ _ _ _ valid n,
    fun e => descriptor_valid D bank image valid (BendMetamodelShape.shapeEquiv.edge e).2.2⟩

-- [proof->req~setmap-semantic-graph~1]
theorem binding_vertices (valid : image.Valid (BendStructure.Registry.encode R).name) (n : Node)
    (x : SourceAmbient (F := F) (H := H) D) :
    x ∈ ((binding D bank image valid).map.code.vertex n).extent ↔
      toOriginal D bank x ∈ Metamodel.Realization.extent D n :=
  source_extents D bank image valid n x

-- Independent live queries all evaluate these fixed descriptions. Replicating
-- source evidence does not introduce a target-model or support premise.
structure Inputs where
  vertex_image : Image.Live (BendStructure.Registry.encode R).name image
  source_image : Image.Live (BendStructure.Registry.encode R).name image
  target_image : Image.Live (BendStructure.Registry.encode R).name image
  action_image : Image.Live (BendStructure.Registry.encode R).name image
  classes : ∀ x, {n // n = BendName.encode (D.className x)}
  maps : ∀ x : ArrowData D.carrier, {n // n = BendName.encode (D.mapName x.2.2)}
  annotations : ∀ x, {i // i = D.predefined x}
  modes : ∀ x : ArrowData D.carrier, {m // m = D.mode x.2.2}
  sources : ∀ x : ArrowData D.carrier, {v // v = x.1}
  targets : ∀ x : ArrowData D.carrier, {v // v = x.2.1}
  formulas : ∀ x, {c // c = BendEffectiveSyntax.raw (bank x).val}
  arguments : BendEffectiveSyntax.Arguments (fun x => BendEffectiveSyntax.raw (bank x).val)
    (fun x a => (BendEffectiveSyntax.raw (bank x).val).binding.edge a)

-- [proof->req~formalcd-realization-boundaries~1]
theorem inputs_exact : Nonempty (Inputs D bank image) ↔ image.Valid (BendStructure.Registry.encode R).name := by
  constructor
  · rintro ⟨h⟩
    exact (Image.live_exact _ _).mp ⟨h.vertex_image⟩
  · intro valid
    obtain ⟨live⟩ := (Image.live_exact _ _).mpr valid
    exact ⟨⟨live,live,live,live,fun x => ⟨_,rfl⟩,fun x => ⟨_,rfl⟩,
      fun x => ⟨_,rfl⟩,fun x => ⟨_,rfl⟩,fun x => ⟨_,rfl⟩,fun x => ⟨_,rfl⟩,
      fun x => ⟨_,rfl⟩,BendEffectiveSyntax.arguments_exact _⟩⟩

-- Every exact bank yields the same full formulas, including binding vertices
-- and each original arity-arrow action. No support/separation premise is used.
-- [proof->req~formalcd-formula-identity~1]
theorem exact_decode {decode : F → BendFormulaIdentity.Original.Raw Voc.signature D.carrier}
    (exact : BendEffectiveSyntax.Exact D.declarations F decode) (x : F) :
    BendEffectiveSyntax.raw (BendEffectiveSyntax.bankEquiv exact x).val = decode x :=
  BendEffectiveSyntax.decoded_raw exact x

-- Every admitted evaluator normalizes to the complete binding action. This
-- covers native callers using another executable evaluator for the same code.
-- [proof->req~formalcd-metamodel-realization~1]
theorem evaluate_exact {decode : F → BendFormulaIdentity.Original.Raw Voc.signature D.carrier}
    {evaluate : ∀ x, ArrowData (Voc.signature.arity (decode x).symbol) → ArrowData D.carrier}
    (exact : BendEffectiveSyntax.Arguments decode evaluate) :
    evaluate = fun x a => (decode x).binding.edge a := by
  funext x a
  exact exact.target x a

-- [proof->req~formalcd-realization-boundaries~1]
theorem every_exact_source {decode : F → BendFormulaIdentity.Original.Raw Voc.signature D.carrier}
    (exact : BendEffectiveSyntax.Exact D.declarations F decode)
    (valid : image.Valid (BendStructure.Registry.encode R).name) :
    Nonempty (Inputs D (BendEffectiveSyntax.bankEquiv exact) image) ∧
      Nonempty (Binding.{_,max av ae} BendMetamodelShape.shape (SourceAmbient (F := F) (H := H) D)) :=
  ⟨(inputs_exact D _ image).mpr valid,⟨binding D (BendEffectiveSyntax.bankEquiv exact) image valid⟩⟩

end FormalCD.BendRealizationArrows
