import Base
import ./Names.bend as ImplNames
import ../../FormalCD/structure/Name.bend as NamesName
import ./Bindings.bend as ImplBindings
import ../shape/Recipe.bend as BindingsRecipe
import ../shape/Roles.bend as BindingsRoles
import ../shape/Slots.bend as BindingsSlots
import ../../DPGraph/semantic/Graph.bend as BindingsGraph
import ../../DPGraph/signature/Arity.bend as BindingsArity
import ../../DPGraph/signature/Index.bend as BindingsIndex
import ./Declarations.bend as ImplDeclarations
import ../../FormalCD/vocabulary/Formula.bend as DeclarationsFormula
import ../../DPGraph/signature/Vocabulary.bend as DeclarationsBuiltin
import ./Metadata.bend as ImplMetadata
import ../../FormalCD/structure/Metadata.bend as MetadataMetadata
import ./Basic.bend as ImplBasic
import ../shape/Realization.bend as BasicRealization
import ../../FormalCD/structure/Raw.bend as BasicRaw
import ../../FormalCD/structure/Supported.bend as BasicSupported
import ../../FormalCD/structure/Arrow.bend as BasicArrow
import ../../FormalCD/vocabulary/Builtins.bend as BasicBuiltins
import ../../DPGraph/semantic/Diagram.bend as BasicDiagram
import ./Membership.bend as ImplMembership
import ../syntax/Data.bend as MembershipSyntax
import ../../DPGraph/semantic/Function.bend as FactsFn
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../shape/Presence.bend as Presence
import ./BindingFixture.bend as BindingFixture
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./Fixture.bend as Fixture
import ./NegativeFixture.bend as NegativeFixture
import ./ObservationFixture.bend as ObservationFixture


# Exact local Shape diagrams, complete declarations, metadata and identity realizations.
# [proof->req~clafer-individual-shapes~1]
law names_valid_append:
  for +first: String
  for +second: String
  for +first_valid: {NamesName.valid(first) == True{} : Bool}
  for second_valid: {NamesName.valid(second) == True{} : Bool}
  ({NamesName.valid(String.append(first,second)) == True{} : Bool})

# [proof->req~clafer-individual-shapes~1]
law names_append_text:
  for +first: NamesName.Name
  for +second: NamesName.Name
  ({NamesName.text(ImplNames.append(first,second)) == String.append(NamesName.text(first),NamesName.text(second)) : String})

# [proof->req~clafer-individual-shapes~1]
law names_target_text:
  for +name: NamesName.Name
  ({NamesName.text(ImplNames.target(name)) == String.append(NamesName.text(name),"*") : String})

# [proof->req~clafer-individual-shapes~1]
law names_append_same:
  for +first: NamesName.Name
  for +first2: NamesName.Name
  for +second: NamesName.Name
  for +second2: NamesName.Name
  for left: NamesName.Same(first,first2)
  for right: NamesName.Same(second,second2)
  (NamesName.Same(ImplNames.append(first,second),ImplNames.append(first2,second2)))

# [proof->req~clafer-individual-shapes~1]
law bindings_inverse_valid:
  for -recipe: BindingsRecipe.Code
  for +parent: BindingsSlots.Enabled(BindingsRecipe.parent(recipe))
  (BindingsGraph.Valid(BindingsArity.Opposite,Bool,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),BindingsArity.opposite(),BindingsRecipe.graph(recipe),ImplBindings.inverse(recipe,parent)))

# [proof->req~clafer-individual-shapes~1]
law bindings_triangle_valid:
  for -recipe: BindingsRecipe.Code
  for +parent: BindingsSlots.Enabled(BindingsRecipe.parent(recipe))
  for +reference: BindingsSlots.Enabled(BindingsRoles.reference(BindingsRecipe.kind(recipe)))
  (BindingsGraph.Valid(BindingsArity.Triangle,BindingsArity.TriangleEdge,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),BindingsArity.triangle(),BindingsRecipe.graph(recipe),ImplBindings.triangle(recipe,parent,reference)))

# [proof->req~clafer-individual-shapes~1]
law bindings_key_valid:
  for -recipe: BindingsRecipe.Code
  for +parent: BindingsSlots.Enabled(BindingsRecipe.parent(recipe))
  for +reference: BindingsSlots.Enabled(BindingsRoles.reference(BindingsRecipe.kind(recipe)))
  (BindingsGraph.Valid(BindingsArity.Fan<BindingsIndex.At(2n)>,BindingsIndex.At(2n),BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),BindingsArity.fan_out(2n),BindingsRecipe.graph(recipe),ImplBindings.key(recipe,parent,reference)))

# [proof->req~clafer-individual-shapes~1]
law declarations_valid:
  for +recipe: BindingsRecipe.Code
  for +d: ImplDeclarations.Declaration<recipe>
  (DeclarationsFormula.Valid(DeclarationsBuiltin.Symbol,BindingsArity.vertices,BindingsArity.edges,BindingsArity.shape,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),BindingsRecipe.graph(recipe),ImplDeclarations.declaration(recipe,d)))

# [proof->req~clafer-individual-shapes~1]
law declarations_indexed:
  for +recipe: BindingsRecipe.Code
  for +d: ImplDeclarations.Declaration<recipe>
  (ImplDeclarations.Entry<recipe,ImplDeclarations.declaration(recipe,d)>)

# [proof->req~clafer-individual-shapes~1]
law declarations_respects:
  for +recipe: BindingsRecipe.Code
  for +p: DeclarationsBuiltin.Symbol
  for +b: BindingsGraph.Code<BindingsArity.vertices(p),BindingsArity.edges(p),BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe)>
  for +c: BindingsGraph.Code<BindingsArity.vertices(p),BindingsArity.edges(p),BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe)>
  for same: BindingsGraph.Same(BindingsArity.vertices(p),BindingsArity.edges(p),BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),b,c)
  for mem: ImplDeclarations.declarations(recipe,p,b)
  (ImplDeclarations.declarations(recipe,p,c))

# [proof->req~clafer-individual-shapes~1]
law metadata_no_inclusion:
  for +recipe: BindingsRecipe.Code
  for +edge: BindingsRecipe.Maps(recipe)
  for equal: MetadataMetadata.ModeAt(BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),Empty,ImplMetadata.code(recipe),edge,MetadataMetadata.Inclusion{})
  (Empty)

# [proof->req~clafer-individual-shapes~1]
law metadata_naming:
  for +recipe: BindingsRecipe.Code
  (MetadataMetadata.Naming<BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),Empty,ImplMetadata.registry(),ImplMetadata.code(recipe)>)

# [proof->req~clafer-individual-shapes~1]
law metadata_live:
  for +recipe: BindingsRecipe.Code
  (MetadataMetadata.Live(BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),Empty,ImplMetadata.code(recipe)))

# [proof->req~clafer-individual-shapes~1]
law metadata_target_name:
  for +recipe: BindingsRecipe.Code
  for +parent: BindingsSlots.Enabled(BindingsRecipe.parent(recipe))
  for +reference: BindingsSlots.Enabled(BindingsRoles.reference(BindingsRecipe.kind(recipe)))
  ({NamesName.text(ImplMetadata.map_name(recipe,BindingsSlots.TargetMap{parent,reference})) == String.append(NamesName.text(BindingsRecipe.name(recipe)),"*") : String})

# [proof->req~clafer-individual-shapes~1]
law basic_ordinary:
  for +recipe: BindingsRecipe.Code
  for +edge: BindingsRecipe.Maps(recipe)
  for proof: MetadataMetadata.ModeAt(BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),Empty,ImplMetadata.code(recipe),edge,MetadataMetadata.Ordinary{})
  (BasicDiagram.Declared(DeclarationsBuiltin.Symbol,BindingsArity.vertices,BindingsArity.edges,BindingsArity.shape,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),BindingsRecipe.graph(recipe),ImplDeclarations.declarations(recipe),DeclarationsBuiltin.SetValued{},BasicArrow.set_valued(DeclarationsBuiltin.Symbol,BindingsArity.vertices,BindingsArity.edges,BasicBuiltins.include,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),BasicBuiltins.code(),BindingsRecipe.graph(recipe),edge)))

# [proof->req~clafer-individual-shapes~1]
law basic_well_formed:
  for +recipe: BindingsRecipe.Code
  (BasicRaw.WellFormed(DeclarationsBuiltin.Symbol,BindingsArity.vertices,BindingsArity.edges,BindingsArity.shape,BasicBuiltins.include,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),Empty,ImplMetadata.registry(),BasicBuiltins.code(),ImplBasic.raw(recipe)))

# [proof->req~clafer-individual-shapes~1]
law basic_diagram:
  for +recipe: BindingsRecipe.Code
  (BasicSupported.CD<DeclarationsBuiltin.Symbol,BindingsArity.vertices,BindingsArity.edges,BindingsArity.shape,BasicBuiltins.include,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),Empty,ImplMetadata.registry(),BasicBuiltins.code()>)

# [proof->req~clafer-individual-shapes~1]
law basic_realization:
  for +recipe: BindingsRecipe.Code
  (BasicRealization.ForRaw(DeclarationsBuiltin.Symbol,BindingsArity.vertices,BindingsArity.edges,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),Empty,recipe,ImplBasic.raw(recipe)))

# [proof->req~clafer-individual-shapes~1]
law basic_supported_realization:
  for +recipe: BindingsRecipe.Code
  (BasicRealization.ForSupported(DeclarationsBuiltin.Symbol,BindingsArity.vertices,BindingsArity.edges,BindingsArity.shape,BasicBuiltins.include,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),Empty,ImplMetadata.registry(),BasicBuiltins.code(),recipe,ImplBasic.diagram(recipe)))

# [proof->req~clafer-individual-shapes~1]
law membership_key_binding:
  for +recipe: BindingsRecipe.Code
  for +formula: DeclarationsFormula.Code<DeclarationsBuiltin.Symbol,BindingsArity.vertices,BindingsArity.edges,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe)>
  for member: ImplDeclarations.Entry<recipe,formula>
  for selected: {DeclarationsFormula.symbol(DeclarationsBuiltin.Symbol,BindingsArity.vertices,BindingsArity.edges,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),formula) == DeclarationsBuiltin.KeyFamily{2n} : DeclarationsBuiltin.Symbol}
  (ImplMembership.KeyWitness(recipe,formula))

# [proof->req~clafer-individual-shapes~1]
law membership_inverse_binding:
  for +recipe: BindingsRecipe.Code
  for +formula: DeclarationsFormula.Code<DeclarationsBuiltin.Symbol,BindingsArity.vertices,BindingsArity.edges,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe)>
  for member: ImplDeclarations.Entry<recipe,formula>
  for selected: {DeclarationsFormula.symbol(DeclarationsBuiltin.Symbol,BindingsArity.vertices,BindingsArity.edges,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),formula) == DeclarationsBuiltin.Inverse{} : DeclarationsBuiltin.Symbol}
  (ImplMembership.InverseWitness(recipe,formula))

# [proof->req~clafer-individual-shapes~1]
law membership_key_conditions:
  for +recipe: BindingsRecipe.Code
  for +formula: DeclarationsFormula.Code<DeclarationsBuiltin.Symbol,BindingsArity.vertices,BindingsArity.edges,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe)>
  for member: ImplDeclarations.Entry<recipe,formula>
  for selected: {DeclarationsFormula.symbol(DeclarationsBuiltin.Symbol,BindingsArity.vertices,BindingsArity.edges,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),formula) == DeclarationsBuiltin.KeyFamily{2n} : DeclarationsBuiltin.Symbol}
  (({BindingsRecipe.kind(recipe) == MembershipSyntax.ReferenceSet{} : MembershipSyntax.DeclKind} & {BindingsRecipe.parent(recipe) == True{} : Bool}))

# [proof->req~clafer-individual-shapes~1]
law membership_inverse_conditions:
  for +recipe: BindingsRecipe.Code
  for +formula: DeclarationsFormula.Code<DeclarationsBuiltin.Symbol,BindingsArity.vertices,BindingsArity.edges,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe)>
  for member: ImplDeclarations.Entry<recipe,formula>
  for selected: {DeclarationsFormula.symbol(DeclarationsBuiltin.Symbol,BindingsArity.vertices,BindingsArity.edges,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),formula) == DeclarationsBuiltin.Inverse{} : DeclarationsBuiltin.Symbol}
  ({BindingsRecipe.parent(recipe) == True{} : Bool})

# [proof->req~clafer-individual-shapes~1]
law membership_inverse_declared:
  for +recipe: BindingsRecipe.Code
  for +parent: BindingsSlots.Enabled(BindingsRecipe.parent(recipe))
  (ImplDeclarations.Entry<recipe,DeclarationsFormula.Formula{DeclarationsBuiltin.Inverse{},ImplBindings.inverse(recipe,parent)}>)

# [proof->req~clafer-individual-shapes~1]
law membership_key_declared:
  for +recipe: BindingsRecipe.Code
  for +set: BindingsSlots.Enabled(ImplDeclarations.is_set(BindingsRecipe.kind(recipe)))
  for +parent: BindingsSlots.Enabled(BindingsRecipe.parent(recipe))
  (ImplDeclarations.Entry<recipe,DeclarationsFormula.Formula{DeclarationsBuiltin.KeyFamily{2n},ImplBindings.key(recipe,parent,ImplDeclarations.set_reference(BindingsRecipe.kind(recipe),set))}>)

# [proof->req~clafer-individual-shapes~1]
law facts_inverse_left:
  for +recipe: BindingsRecipe.Code
  for +parent: BindingsSlots.Enabled(BindingsRecipe.parent(recipe))
  (FactsFn.At(BindingsArity.Opposite,BindingsRecipe.Classes(recipe),BindingsGraph.vertex_code(BindingsArity.Opposite,Bool,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),ImplBindings.inverse(recipe,parent)),BindingsArity.Left{},BindingsSlots.SourceClass{parent}))

# [proof->req~clafer-individual-shapes~1]
law facts_inverse_right:
  for +recipe: BindingsRecipe.Code
  for +parent: BindingsSlots.Enabled(BindingsRecipe.parent(recipe))
  (FactsFn.At(BindingsArity.Opposite,BindingsRecipe.Classes(recipe),BindingsGraph.vertex_code(BindingsArity.Opposite,Bool,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),ImplBindings.inverse(recipe,parent)),BindingsArity.Right{},BindingsSlots.HeadClass{}))

# [proof->req~clafer-individual-shapes~1]
law facts_inverse_head:
  for +recipe: BindingsRecipe.Code
  for +parent: BindingsSlots.Enabled(BindingsRecipe.parent(recipe))
  (FactsFn.At(Bool,BindingsRecipe.Maps(recipe),BindingsGraph.edge_code(BindingsArity.Opposite,Bool,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),ImplBindings.inverse(recipe,parent)),False{},BindingsSlots.HeadMap{parent}))

# [proof->req~clafer-individual-shapes~1]
law facts_inverse_parent:
  for +recipe: BindingsRecipe.Code
  for +parent: BindingsSlots.Enabled(BindingsRecipe.parent(recipe))
  (FactsFn.At(Bool,BindingsRecipe.Maps(recipe),BindingsGraph.edge_code(BindingsArity.Opposite,Bool,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),ImplBindings.inverse(recipe,parent)),True{},BindingsSlots.ParentMap{parent}))

# [proof->req~clafer-individual-shapes~1]
law facts_triangle_first:
  for +recipe: BindingsRecipe.Code
  for +parent: BindingsSlots.Enabled(BindingsRecipe.parent(recipe))
  for +reference: BindingsSlots.Enabled(BindingsRoles.reference(BindingsRecipe.kind(recipe)))
  (FactsFn.At(BindingsArity.Triangle,BindingsRecipe.Classes(recipe),BindingsGraph.vertex_code(BindingsArity.Triangle,BindingsArity.TriangleEdge,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),ImplBindings.triangle(recipe,parent,reference)),BindingsArity.First{},BindingsSlots.SourceClass{parent}))

# [proof->req~clafer-individual-shapes~1]
law facts_triangle_middle:
  for +recipe: BindingsRecipe.Code
  for +parent: BindingsSlots.Enabled(BindingsRecipe.parent(recipe))
  for +reference: BindingsSlots.Enabled(BindingsRoles.reference(BindingsRecipe.kind(recipe)))
  (FactsFn.At(BindingsArity.Triangle,BindingsRecipe.Classes(recipe),BindingsGraph.vertex_code(BindingsArity.Triangle,BindingsArity.TriangleEdge,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),ImplBindings.triangle(recipe,parent,reference)),BindingsArity.Middle{},BindingsSlots.HeadClass{}))

# [proof->req~clafer-individual-shapes~1]
law facts_triangle_last:
  for +recipe: BindingsRecipe.Code
  for +parent: BindingsSlots.Enabled(BindingsRecipe.parent(recipe))
  for +reference: BindingsSlots.Enabled(BindingsRoles.reference(BindingsRecipe.kind(recipe)))
  (FactsFn.At(BindingsArity.Triangle,BindingsRecipe.Classes(recipe),BindingsGraph.vertex_code(BindingsArity.Triangle,BindingsArity.TriangleEdge,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),ImplBindings.triangle(recipe,parent,reference)),BindingsArity.Last{},BindingsSlots.TargetClass{reference}))

# [proof->req~clafer-individual-shapes~1]
law facts_triangle_head:
  for +recipe: BindingsRecipe.Code
  for +parent: BindingsSlots.Enabled(BindingsRecipe.parent(recipe))
  for +reference: BindingsSlots.Enabled(BindingsRoles.reference(BindingsRecipe.kind(recipe)))
  (FactsFn.At(BindingsArity.TriangleEdge,BindingsRecipe.Maps(recipe),BindingsGraph.edge_code(BindingsArity.Triangle,BindingsArity.TriangleEdge,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),ImplBindings.triangle(recipe,parent,reference)),BindingsArity.FirstArrow{},BindingsSlots.HeadMap{parent}))

# [proof->req~clafer-individual-shapes~1]
law facts_triangle_deref:
  for +recipe: BindingsRecipe.Code
  for +parent: BindingsSlots.Enabled(BindingsRecipe.parent(recipe))
  for +reference: BindingsSlots.Enabled(BindingsRoles.reference(BindingsRecipe.kind(recipe)))
  (FactsFn.At(BindingsArity.TriangleEdge,BindingsRecipe.Maps(recipe),BindingsGraph.edge_code(BindingsArity.Triangle,BindingsArity.TriangleEdge,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),ImplBindings.triangle(recipe,parent,reference)),BindingsArity.SecondArrow{},BindingsSlots.DereferenceMap{reference}))

# [proof->req~clafer-individual-shapes~1]
law facts_triangle_target:
  for +recipe: BindingsRecipe.Code
  for +parent: BindingsSlots.Enabled(BindingsRecipe.parent(recipe))
  for +reference: BindingsSlots.Enabled(BindingsRoles.reference(BindingsRecipe.kind(recipe)))
  (FactsFn.At(BindingsArity.TriangleEdge,BindingsRecipe.Maps(recipe),BindingsGraph.edge_code(BindingsArity.Triangle,BindingsArity.TriangleEdge,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),ImplBindings.triangle(recipe,parent,reference)),BindingsArity.DirectArrow{},BindingsSlots.TargetMap{parent,reference}))

# [proof->req~clafer-individual-shapes~1]
law facts_key_center:
  for +recipe: BindingsRecipe.Code
  for +parent: BindingsSlots.Enabled(BindingsRecipe.parent(recipe))
  for +reference: BindingsSlots.Enabled(BindingsRoles.reference(BindingsRecipe.kind(recipe)))
  (FactsFn.At(BindingsArity.Fan<BindingsIndex.At(2n)>,BindingsRecipe.Classes(recipe),BindingsGraph.vertex_code(BindingsArity.Fan<BindingsIndex.At(2n)>,BindingsIndex.At(2n),BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),ImplBindings.key(recipe,parent,reference)),BindingsArity.Center{},BindingsSlots.HeadClass{}))

# [proof->req~clafer-individual-shapes~1]
law facts_key_source:
  for +recipe: BindingsRecipe.Code
  for +parent: BindingsSlots.Enabled(BindingsRecipe.parent(recipe))
  for +reference: BindingsSlots.Enabled(BindingsRoles.reference(BindingsRecipe.kind(recipe)))
  (FactsFn.At(BindingsArity.Fan<BindingsIndex.At(2n)>,BindingsRecipe.Classes(recipe),BindingsGraph.vertex_code(BindingsArity.Fan<BindingsIndex.At(2n)>,BindingsIndex.At(2n),BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),ImplBindings.key(recipe,parent,reference)),BindingsArity.Member{BindingsIndex.ZeroIndex{}},BindingsSlots.SourceClass{parent}))

# [proof->req~clafer-individual-shapes~1]
law facts_key_target:
  for +recipe: BindingsRecipe.Code
  for +parent: BindingsSlots.Enabled(BindingsRecipe.parent(recipe))
  for +reference: BindingsSlots.Enabled(BindingsRoles.reference(BindingsRecipe.kind(recipe)))
  (FactsFn.At(BindingsArity.Fan<BindingsIndex.At(2n)>,BindingsRecipe.Classes(recipe),BindingsGraph.vertex_code(BindingsArity.Fan<BindingsIndex.At(2n)>,BindingsIndex.At(2n),BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),ImplBindings.key(recipe,parent,reference)),BindingsArity.Member{BindingsIndex.NextIndex{BindingsIndex.ZeroIndex{}}},BindingsSlots.TargetClass{reference}))

# [proof->req~clafer-individual-shapes~1]
law facts_key_parent:
  for +recipe: BindingsRecipe.Code
  for +parent: BindingsSlots.Enabled(BindingsRecipe.parent(recipe))
  for +reference: BindingsSlots.Enabled(BindingsRoles.reference(BindingsRecipe.kind(recipe)))
  (FactsFn.At(BindingsIndex.At(2n),BindingsRecipe.Maps(recipe),BindingsGraph.edge_code(BindingsArity.Fan<BindingsIndex.At(2n)>,BindingsIndex.At(2n),BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),ImplBindings.key(recipe,parent,reference)),BindingsIndex.ZeroIndex{},BindingsSlots.ParentMap{parent}))

# [proof->req~clafer-individual-shapes~1]
law facts_key_deref:
  for +recipe: BindingsRecipe.Code
  for +parent: BindingsSlots.Enabled(BindingsRecipe.parent(recipe))
  for +reference: BindingsSlots.Enabled(BindingsRoles.reference(BindingsRecipe.kind(recipe)))
  (FactsFn.At(BindingsIndex.At(2n),BindingsRecipe.Maps(recipe),BindingsGraph.edge_code(BindingsArity.Fan<BindingsIndex.At(2n)>,BindingsIndex.At(2n),BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),ImplBindings.key(recipe,parent,reference)),BindingsIndex.NextIndex{BindingsIndex.ZeroIndex{}},BindingsSlots.DereferenceMap{reference}))

# [proof->req~clafer-individual-shapes~1]
law facts_head_name:
  for +recipe: BindingsRecipe.Code
  (NamesName.Same(ImplMetadata.class_name(recipe,BindingsSlots.HeadClass{}),BindingsRecipe.name(recipe)))

# [proof->req~clafer-individual-shapes~1]
law facts_source_name:
  for +recipe: BindingsRecipe.Code
  for +parent: BindingsSlots.Enabled(BindingsRecipe.parent(recipe))
  (NamesName.Same(ImplMetadata.class_name(recipe,BindingsSlots.SourceClass{parent}),NamesName.Name{"source",{==}}))

# [proof->req~clafer-individual-shapes~1]
law facts_target_name:
  for +recipe: BindingsRecipe.Code
  for +reference: BindingsSlots.Enabled(BindingsRoles.reference(BindingsRecipe.kind(recipe)))
  (NamesName.Same(ImplMetadata.class_name(recipe,BindingsSlots.TargetClass{reference}),NamesName.Name{"target",{==}}))

# [proof->req~clafer-individual-shapes~1]
law facts_head_map_name:
  for +recipe: BindingsRecipe.Code
  for +parent: BindingsSlots.Enabled(BindingsRecipe.parent(recipe))
  (NamesName.Same(ImplMetadata.map_name(recipe,BindingsSlots.HeadMap{parent}),BindingsRecipe.name(recipe)))

# [proof->req~clafer-individual-shapes~1]
law facts_parent_map_name:
  for +recipe: BindingsRecipe.Code
  for +parent: BindingsSlots.Enabled(BindingsRecipe.parent(recipe))
  (NamesName.Same(ImplMetadata.map_name(recipe,BindingsSlots.ParentMap{parent}),NamesName.Name{"parent",{==}}))

# [proof->req~clafer-individual-shapes~1]
law facts_deref_map_name:
  for +recipe: BindingsRecipe.Code
  for +reference: BindingsSlots.Enabled(BindingsRoles.reference(BindingsRecipe.kind(recipe)))
  (NamesName.Same(ImplMetadata.map_name(recipe,BindingsSlots.DereferenceMap{reference}),NamesName.Name{"dref",{==}}))



law candidate_declared:
  (BasicDiagram.Declared(DeclarationsBuiltin.Symbol,BindingsArity.vertices,BindingsArity.edges,BindingsArity.shape,BindingsRecipe.Classes(BindingFixture.set()),BindingsRecipe.Maps(BindingFixture.set()),BindingsRecipe.graph(BindingFixture.set()),ImplDeclarations.declarations(BindingFixture.set()),DeclarationsBuiltin.KeyFamily{2n},BindingFixture.key(Candidate.canonical())))

law bindingfixture_swapped_valid:
  (BindingsGraph.Valid(BindingsArity.Fan<BindingsIndex.At(2n)>,BindingsIndex.At(2n),BindingsRecipe.Classes(BindingFixture.set()),BindingsRecipe.Maps(BindingFixture.set()),BindingsArity.fan_out(2n),BindingsRecipe.graph(BindingFixture.set()),BindingFixture.swapped()))

law bindingfixture_key_valid:
  for +flag: Bool
  (BindingsGraph.Valid(BindingsArity.Fan<BindingsIndex.At(2n)>,BindingsIndex.At(2n),BindingsRecipe.Classes(BindingFixture.set()),BindingsRecipe.Maps(BindingFixture.set()),BindingsArity.fan_out(2n),BindingsRecipe.graph(BindingFixture.set()),BindingFixture.key(flag)))

law bindingfixture_image_exact:
  for +flag: Bool
  for +i: BindingsIndex.At(2n)
  ({BindingFixture.observed(flag,i) == BindingFixture.image(flag,i) : BindingsRecipe.Maps(BindingFixture.set())})

law bindingfixture_swapped_not_same:
  for same: BindingsGraph.Same(BindingsArity.Fan<BindingsIndex.At(2n)>,BindingsIndex.At(2n),BindingsRecipe.Classes(BindingFixture.set()),BindingsRecipe.Maps(BindingFixture.set()),ImplBindings.key(BindingFixture.set(),Unit{},Unit{}),BindingFixture.swapped())
  (Empty)

law bindingfixture_root_key_valid:
  (BindingsGraph.Valid(BindingsArity.Fan<BindingsIndex.At(2n)>,BindingsIndex.At(2n),BindingsRecipe.Classes(BindingFixture.recipe(MembershipSyntax.ReferenceSet{},False{})),BindingsRecipe.Maps(BindingFixture.recipe(MembershipSyntax.ReferenceSet{},False{})),BindingsArity.fan_out(2n),BindingsRecipe.graph(BindingFixture.recipe(MembershipSyntax.ReferenceSet{},False{})),BindingFixture.root_key()))

law negativefixture_swapped_rejected:
  for member: ImplDeclarations.Entry<BindingFixture.set(),DeclarationsFormula.Formula{DeclarationsBuiltin.KeyFamily{2n},BindingFixture.swapped()}>
  (Empty)

law negativefixture_bag_target_not_set:
  for member: ImplDeclarations.Entry<BindingFixture.bag(),NegativeFixture.bag_set_formula()>
  (Empty)

law negativefixture_bag_no_key:
  for +formula: DeclarationsFormula.Code<DeclarationsBuiltin.Symbol,BindingsArity.vertices,BindingsArity.edges,BindingsRecipe.Classes(BindingFixture.bag()),BindingsRecipe.Maps(BindingFixture.bag())>
  for member: ImplDeclarations.Entry<BindingFixture.bag(),formula>
  for selected: {DeclarationsFormula.symbol(DeclarationsBuiltin.Symbol,BindingsArity.vertices,BindingsArity.edges,BindingsRecipe.Classes(BindingFixture.bag()),BindingsRecipe.Maps(BindingFixture.bag()),formula) == DeclarationsBuiltin.KeyFamily{2n} : DeclarationsBuiltin.Symbol}
  (Empty)

law negativefixture_root_set_no_key:
  for +formula: DeclarationsFormula.Code<DeclarationsBuiltin.Symbol,BindingsArity.vertices,BindingsArity.edges,BindingsRecipe.Classes(BindingFixture.recipe(MembershipSyntax.ReferenceSet{},False{})),BindingsRecipe.Maps(BindingFixture.recipe(MembershipSyntax.ReferenceSet{},False{}))>
  for member: ImplDeclarations.Entry<BindingFixture.recipe(MembershipSyntax.ReferenceSet{},False{}),formula>
  for selected: {DeclarationsFormula.symbol(DeclarationsBuiltin.Symbol,BindingsArity.vertices,BindingsArity.edges,BindingsRecipe.Classes(BindingFixture.recipe(MembershipSyntax.ReferenceSet{},False{})),BindingsRecipe.Maps(BindingFixture.recipe(MembershipSyntax.ReferenceSet{},False{})),formula) == DeclarationsBuiltin.KeyFamily{2n} : DeclarationsBuiltin.Symbol}
  (Empty)

law negativefixture_empty_root_bank:
  for +formula: DeclarationsFormula.Code<DeclarationsBuiltin.Symbol,BindingsArity.vertices,BindingsArity.edges,BindingsRecipe.Classes(BindingFixture.recipe(MembershipSyntax.Basic{},False{})),BindingsRecipe.Maps(BindingFixture.recipe(MembershipSyntax.Basic{},False{}))>
  for member: ImplDeclarations.Entry<BindingFixture.recipe(MembershipSyntax.Basic{},False{}),formula>
  (Empty)

law observationfixture_set_target_respects:
  for +recipe: BindingsRecipe.Code
  for +f: DeclarationsFormula.Code<DeclarationsBuiltin.Symbol,BindingsArity.vertices,BindingsArity.edges,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe)>
  for +g: DeclarationsFormula.Code<DeclarationsBuiltin.Symbol,BindingsArity.vertices,BindingsArity.edges,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe)>
  for same: DeclarationsFormula.Same(DeclarationsBuiltin.Symbol,BindingsArity.vertices,BindingsArity.edges,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),f,g)
  (FactsFn.Same(Unit,Bool,ObservationFixture.set_target_observe(recipe,f),ObservationFixture.set_target_observe(recipe,g)))

law observationfixture_key_deref_respects:
  for +recipe: BindingsRecipe.Code
  for +f: DeclarationsFormula.Code<DeclarationsBuiltin.Symbol,BindingsArity.vertices,BindingsArity.edges,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe)>
  for +g: DeclarationsFormula.Code<DeclarationsBuiltin.Symbol,BindingsArity.vertices,BindingsArity.edges,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe)>
  for same: DeclarationsFormula.Same(DeclarationsBuiltin.Symbol,BindingsArity.vertices,BindingsArity.edges,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),f,g)
  (FactsFn.Same(Unit,Bool,ObservationFixture.key_deref_observe(recipe,f),ObservationFixture.key_deref_observe(recipe,g)))

law fixture_declared:
  for +recipe: BindingsRecipe.Code
  for +item: ImplDeclarations.Declaration<recipe>
  (BasicDiagram.Declared(DeclarationsBuiltin.Symbol,BindingsArity.vertices,BindingsArity.edges,BindingsArity.shape,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),BindingsRecipe.graph(recipe),ImplDeclarations.declarations(recipe), DeclarationsFormula.symbol(DeclarationsBuiltin.Symbol,BindingsArity.vertices,BindingsArity.edges,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),ImplDeclarations.declaration(recipe,item)), DeclarationsFormula.binding(DeclarationsBuiltin.Symbol,BindingsArity.vertices,BindingsArity.edges,BindingsRecipe.Classes(recipe),BindingsRecipe.Maps(recipe),ImplDeclarations.declaration(recipe,item))))

law fixture_diagram:
  for +kind: MembershipSyntax.DeclKind
  for +parent: Bool
  (BasicSupported.CD<DeclarationsBuiltin.Symbol,BindingsArity.vertices,BindingsArity.edges,BindingsArity.shape,BasicBuiltins.include,BindingsRecipe.Classes(BindingFixture.recipe(kind,parent)),BindingsRecipe.Maps(BindingFixture.recipe(kind,parent)),Empty,ImplMetadata.registry(),BasicBuiltins.code()>)

law fixture_identity:
  for +kind: MembershipSyntax.DeclKind
  for +parent: Bool
  (BasicRealization.ForSupported(DeclarationsBuiltin.Symbol,BindingsArity.vertices,BindingsArity.edges,BindingsArity.shape,BasicBuiltins.include,BindingsRecipe.Classes(BindingFixture.recipe(kind,parent)),BindingsRecipe.Maps(BindingFixture.recipe(kind,parent)),Empty,ImplMetadata.registry(),BasicBuiltins.code(),BindingFixture.recipe(kind,parent),Fixture.diagram(kind,parent)))

law fixture_key_declared:
  (BasicDiagram.Declared(DeclarationsBuiltin.Symbol,BindingsArity.vertices,BindingsArity.edges,BindingsArity.shape,BindingsRecipe.Classes(BindingFixture.set()),BindingsRecipe.Maps(BindingFixture.set()),BindingsRecipe.graph(BindingFixture.set()),ImplDeclarations.declarations(BindingFixture.set()),DeclarationsBuiltin.KeyFamily{2n},BindingFixture.key(True{})))

law fixture_invalid_interval_diagram:
  (BasicSupported.CD<DeclarationsBuiltin.Symbol,BindingsArity.vertices,BindingsArity.edges,BindingsArity.shape,BasicBuiltins.include,BindingsRecipe.Classes(Fixture.invalid_interval()),BindingsRecipe.Maps(Fixture.invalid_interval()),Empty,ImplMetadata.registry(),BasicBuiltins.code()>)

law fixture_empty_name_diagram:
  (BasicSupported.CD<DeclarationsBuiltin.Symbol,BindingsArity.vertices,BindingsArity.edges,BindingsArity.shape,BasicBuiltins.include,BindingsRecipe.Classes(Fixture.empty_name()),BindingsRecipe.Maps(Fixture.empty_name()),Empty,ImplMetadata.registry(),BasicBuiltins.code()>)

law fixture_unicode_name_exact:
  (NamesName.Same(Fixture.unicode_target_name(),NamesName.Name{"相机📷*",{==}}))

law fixture_empty_name_exact:
  (NamesName.Same(Fixture.empty_target_name(),NamesName.Name{"*",{==}}))

law fixture_inverse_image_exact:
  ({Fixture.inverse_image() == BindingsSlots.HeadMap{Unit{}} : BindingsRecipe.Maps(BindingFixture.set())})

law fixture_triangle_image_exact:
  ({Fixture.triangle_image() == BindingsSlots.TargetMap{Unit{},Unit{}} : BindingsRecipe.Maps(BindingFixture.set())})

law observations:
  ({Comparison.main() == [1n,1n,1n,1n,1n,1n,0n,0n,0n,2n,2n,1n,1n,1n,1n,0n,3n,1n] : List<&2,Nat>})
