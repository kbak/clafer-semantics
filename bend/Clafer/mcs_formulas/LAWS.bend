import Base
import ./Code.bend as ImplCode
import ../../DPGraph/semantic/Function.bend as CodeFn
import ../../DPGraph/semantic/Graph.bend as CodeGraph
import ../../DPGraph/semantic/Diagram.bend as CodeDiagram
import ../../FormalCD/vocabulary/Formula.bend as CodeFormula
import ./Bag.bend as ImplBag
import ./Arguments.bend as ImplArguments
import ./Bank.bend as ImplBank
import ./WellFormed.bend as ImplWellFormed
import ./Bundle.bend as ImplBundle
import ../mcs_family/Family.bend as BundleFamily
import ../mcs_family/WellFormed.bend as BundleFamilyValidity
import ../mcs_family/Occurrence.bend as BundleOccurrence
import ../mcs_family/Roles.bend as BundleRoles
import ../mcs_family/Cojoining.bend as BundleCojoining
import ../mcs_labels/Code.bend as BundleLabels
import ../mcs_labels/Naming.bend as BundleNaming
import ./LocalBinding.bend as ImplLocalBinding
import ../shape/Recipe.bend as LocalBindingRecipe
import ./Local.bend as ImplLocal
import ../shape_diagram/Declarations.bend as LocalShapeDeclarations
import ../../DPGraph/signature/Vocabulary.bend as LocalBuiltin
import ../../DPGraph/signature/Arity.bend as LocalArity
import ../../DPGraph/ambient/Vertex.bend as Box
import ../../DPGraph/isomorphism/Iso.bend as Relation
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/span/Fixture.bend as Old
import ../mcs_family/Canonical.bend as Canonical
import ../mcs_family/PositiveFixture.bend as LogicFamily
import ../mcs_family/Rank.bend as Rank
import ../mcs_family/Reference.bend as Reference
import ../mcs_labels/NameFixture.bend as Names
import ../mcs_labels/PositiveFixture.bend as Naming
import ../mcs_labels/SourceFixture.bend as Host
import ../shape/Slots.bend as Slots
import ../syntax/Data.bend as Syntax
import ../syntax/Kinds.bend as Kinds
import ./BagFixture.bend as BagFixture
import ./BankFixture.bend as BankFixture
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./EvaluationFixture.bend as EvaluationFixture
import ./FamilyValidFixture.bend as FamilyValidFixture
import ./Fixture.bend as Fixture
import ./IntegrationFixture.bend as IntegrationFixture
import ./IsolatedFixture.bend as IsolatedFixture
import ./MovedFixture.bend as MovedFixture
import ./PermutationFixture.bend as PermutationFixture
import ./PositiveFixture.bend as PositiveFixture
import ./SourceFixture.bend as SourceFixture
import ./ZeroFixture.bend as ZeroFixture


# Exact MCS formula images, original occurrence bags, and separate disciplines.
# [proof->req~clafer-mcs-formulas~1]
law code_contains:
  for -C: Data
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +code: ImplCode.Code<C,V,E,F,S,A,R>
  for +id: F
  for +f: CodeFormula.Code<S,A,R,V,E>
  for observed: CodeFn.At(F,CodeFormula.Code<S,A,R,V,E>,ImplCode.formulas(C,V,E,F,S,A,R,code),id,f)
  (ImplCode.Member(C,V,E,F,S,A,R,code,CodeFormula.symbol(S,A,R,V,E,f),CodeFormula.binding(S,A,R,V,E,f)))

# [proof->req~clafer-mcs-formulas~1]
law code_respects:
  for -C: Data
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +code: ImplCode.Code<C,V,E,F,S,A,R>
  for +p: S
  for +first: CodeGraph.Code<A(p),R(p),V,E>
  for +second: CodeGraph.Code<A(p),R(p),V,E>
  for same: CodeGraph.Same(A(p),R(p),V,E,first,second)
  for member: ImplCode.Member(C,V,E,F,S,A,R,code,p,first)
  (ImplCode.Member(C,V,E,F,S,A,R,code,p,second))

# [proof->req~clafer-mcs-formulas~1]
law code_diagram:
  for -C: Data
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +shape: CodeGraph.Shape<V,E>
  for +code: ImplCode.Code<C,V,E,F,S,A,R>
  for endpoints: CodeGraph.ShapeValid(V,E,shape)
  (CodeDiagram.Object<S,A,R,V,E>)

# [proof->req~clafer-mcs-formulas~1]
law bag_same_targets:
  for -L: Data
  for -E: Data
  for +left: CodeFn.Code<L,E>
  for +right: CodeFn.Code<L,E>
  for same: CodeFn.Same(L,E,left,right)
  (ImplBag.Bijection<L,L,E,left,right>)

# [proof->req~clafer-mcs-formulas~1]
law bag_refl:
  for -L: Data
  for -E: Data
  for +target: CodeFn.Code<L,E>
  (ImplBag.Bijection<L,L,E,target,target>)

# [proof->req~clafer-mcs-formulas~1]
law bag_symm:
  for -L: Data
  for -K: Data
  for -E: Data
  for +left: CodeFn.Code<L,E>
  for +right: CodeFn.Code<K,E>
  for same: ImplBag.Bijection<L,K,E,left,right>
  (ImplBag.Bijection<K,L,E,right,left>)

# [proof->req~clafer-mcs-formulas~1]
law arguments_refl:
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -V: Data
  for -E: Data
  for +formula: CodeFormula.Code<S,A,R,V,E>
  (ImplArguments.SameBag(S,A,R,V,E,formula,formula))

# [proof->req~clafer-mcs-formulas~1]
law arguments_of_formula_same:
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -V: Data
  for -E: Data
  for +f: CodeFormula.Code<S,A,R,V,E>
  for +g: CodeFormula.Code<S,A,R,V,E>
  for same: CodeFormula.Same(S,A,R,V,E,f,g)
  (({CodeFormula.symbol(S,A,R,V,E,f) == CodeFormula.symbol(S,A,R,V,E,g) : S} & ImplArguments.SameBag(S,A,R,V,E,f,g)))

# [proof->req~clafer-mcs-formulas~1]
law arguments_realizes:
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -arity: @s: S -> CodeGraph.Shape<A(s),R(s)>
  for -V: Data
  for -E: Data
  for +shape: CodeGraph.Shape<V,E>
  for +formula: CodeFormula.Code<S,A,R,V,E>
  for valid: CodeFormula.Valid(S,A,R,arity,V,E,shape,formula)
  (CodeFn.Realizes(ImplArguments.Args(S,A,R,V,E,formula),E,ImplArguments.evaluation(S,A,R,V,E,formula)))

# [proof->req~clafer-mcs-formulas~1]
law bank_bindings:
  for -C: Data
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -arity: @s: S -> CodeGraph.Shape<A(s),R(s)>
  for -shape: CodeGraph.Shape<V,E>
  for +code: ImplCode.Code<C,V,E,F,S,A,R>
  for admitted: ImplBank.Admission(C,V,E,F,S,A,R,arity,shape,code)
  (ImplCode.Bindings(C,V,E,F,S,A,R,arity,shape,code))

# [proof->req~clafer-mcs-formulas~1]
law bank_live:
  for -C: Data
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -arity: @s: S -> CodeGraph.Shape<A(s),R(s)>
  for -shape: CodeGraph.Shape<V,E>
  for +code: ImplCode.Code<C,V,E,F,S,A,R>
  for admitted: ImplBank.Admission(C,V,E,F,S,A,R,arity,shape,code)
  (CodeFn.Realizes(F,CodeFormula.Code<S,A,R,V,E>,ImplCode.formulas(C,V,E,F,S,A,R,code)))

# [proof->req~clafer-mcs-formulas~1]
law bank_admit:
  for -C: Data
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -arity: @s: S -> CodeGraph.Shape<A(s),R(s)>
  for -shape: CodeGraph.Shape<V,E>
  for +code: ImplCode.Code<C,V,E,F,S,A,R>
  for values: CodeFn.Realizes(F,CodeFormula.Code<S,A,R,V,E>,ImplCode.formulas(C,V,E,F,S,A,R,code))
  for valid: ImplCode.Bindings(C,V,E,F,S,A,R,arity,shape,code)
  (ImplBank.Admission(C,V,E,F,S,A,R,arity,shape,code))

# [proof->req~clafer-mcs-formulas~1]
law bank_declared_at:
  for -C: Data
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -arity: @s: S -> CodeGraph.Shape<A(s),R(s)>
  for -shape: CodeGraph.Shape<V,E>
  for +code: ImplCode.Code<C,V,E,F,S,A,R>
  for +id: F
  for observed: ImplBank.At(C,V,E,F,S,A,R,arity,shape,code,id)
  (&f: CodeFormula.Code<S,A,R,V,E> -> (CodeFn.At(F,CodeFormula.Code<S,A,R,V,E>,ImplCode.formulas(C,V,E,F,S,A,R,code),id,f) & CodeDiagram.Declared(S,A,R,arity,V,E,shape,ImplCode.Member(C,V,E,F,S,A,R,code),CodeFormula.symbol(S,A,R,V,E,f),CodeFormula.binding(S,A,R,V,E,f))))

# [proof->req~clafer-mcs-formulas~1]
law wellformed_no_zero_arrow:
  for -C: Data
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +code: ImplCode.Code<C,V,E,F,S,A,R>
  for valid: ImplWellFormed.WellFormed<C,V,E,F,S,A,R,code>
  for +id: F
  for empty: ImplWellFormed.EmptyArgs(C,V,E,F,S,A,R,code,id)
  (Empty)

# [proof->req~clafer-mcs-formulas~1]
law wellformed_formula_injective:
  for -C: Data
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +code: ImplCode.Code<C,V,E,F,S,A,R>
  for key: ImplWellFormed.LiteralKey(C,V,E,F,S,A,R,code)
  for +i: F
  for +j: F
  for +f: CodeFormula.Code<S,A,R,V,E>
  for +g: CodeFormula.Code<S,A,R,V,E>
  for first: CodeFn.At(F,CodeFormula.Code<S,A,R,V,E>,ImplCode.formulas(C,V,E,F,S,A,R,code),i,f)
  for second: CodeFn.At(F,CodeFormula.Code<S,A,R,V,E>,ImplCode.formulas(C,V,E,F,S,A,R,code),j,g)
  for same: CodeFormula.Same(S,A,R,V,E,f,g)
  ({i == j : F})

# [proof->req~clafer-mcs-formulas~1]
law wellformed_well_formed_injective:
  for -C: Data
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +code: ImplCode.Code<C,V,E,F,S,A,R>
  for valid: ImplWellFormed.WellFormed<C,V,E,F,S,A,R,code>
  for +i: F
  for +j: F
  for +f: CodeFormula.Code<S,A,R,V,E>
  for +g: CodeFormula.Code<S,A,R,V,E>
  for first: CodeFn.At(F,CodeFormula.Code<S,A,R,V,E>,ImplCode.formulas(C,V,E,F,S,A,R,code),i,f)
  for second: CodeFn.At(F,CodeFormula.Code<S,A,R,V,E>,ImplCode.formulas(C,V,E,F,S,A,R,code),j,g)
  for same: CodeFormula.Same(S,A,R,V,E,f,g)
  ({i == j : F})

# [proof->req~clafer-mcs-metamodel~1]
law bundle_family_valid:
  for -C: Data
  for -V: Data
  for -F: Data
  for -CR: Data
  for -MR: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +family: BundleFamily.Code<C>
  for +roles: BundleRoles.Code<C,V,family>
  for +labels: BundleLabels.Code<V,BundleOccurrence.MapId<C,family>,CR,MR>
  for +formulas: ImplCode.Code<C,V,BundleOccurrence.MapId<C,family>,F,S,A,R>
  for valid: ImplBundle.ValidParts<C,V,F,CR,MR,S,A,R,family,roles,labels,formulas>
  (BundleFamilyValidity.WellFormed<C,family>)

# [proof->req~clafer-mcs-metamodel~1]
law bundle_cojoining:
  for -C: Data
  for -V: Data
  for -F: Data
  for -CR: Data
  for -MR: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +family: BundleFamily.Code<C>
  for +roles: BundleRoles.Code<C,V,family>
  for +labels: BundleLabels.Code<V,BundleOccurrence.MapId<C,family>,CR,MR>
  for +formulas: ImplCode.Code<C,V,BundleOccurrence.MapId<C,family>,F,S,A,R>
  for valid: ImplBundle.ValidParts<C,V,F,CR,MR,S,A,R,family,roles,labels,formulas>
  (BundleCojoining.Cojoining<C,V,family,roles>)

# [proof->req~clafer-mcs-metamodel~1]
law bundle_naming:
  for -C: Data
  for -V: Data
  for -F: Data
  for -CR: Data
  for -MR: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +family: BundleFamily.Code<C>
  for +roles: BundleRoles.Code<C,V,family>
  for +labels: BundleLabels.Code<V,BundleOccurrence.MapId<C,family>,CR,MR>
  for +formulas: ImplCode.Code<C,V,BundleOccurrence.MapId<C,family>,F,S,A,R>
  for valid: ImplBundle.ValidParts<C,V,F,CR,MR,S,A,R,family,roles,labels,formulas>
  (BundleNaming.Naming<C,V,CR,MR,family,roles,labels>)

# [proof->req~clafer-mcs-metamodel~1]
law bundle_formulas_valid:
  for -C: Data
  for -V: Data
  for -F: Data
  for -CR: Data
  for -MR: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +family: BundleFamily.Code<C>
  for +roles: BundleRoles.Code<C,V,family>
  for +labels: BundleLabels.Code<V,BundleOccurrence.MapId<C,family>,CR,MR>
  for +formulas: ImplCode.Code<C,V,BundleOccurrence.MapId<C,family>,F,S,A,R>
  for valid: ImplBundle.ValidParts<C,V,F,CR,MR,S,A,R,family,roles,labels,formulas>
  (ImplWellFormed.WellFormed<C,V,BundleOccurrence.MapId<C,family>,F,S,A,R,formulas>)

# [proof->req~clafer-mcs-metamodel~1]
law bundle_diagram:
  for -C: Data
  for -V: Data
  for -F: Data
  for -CR: Data
  for -MR: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +code: ImplBundle.Code<C,V,F,CR,MR,S,A,R>
  for endpoints: ImplBundle.Endpoints(C,V,F,CR,MR,S,A,R,code)
  (CodeDiagram.Object<S,A,R,V,ImplBundle.Maps(C,V,F,CR,MR,S,A,R,code)>)

# [proof->req~clafer-mcs-metamodel~1]
law bundle_model_diagram:
  for -C: Data
  for -V: Data
  for -F: Data
  for -CR: Data
  for -MR: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -arity: @s: S -> CodeGraph.Shape<A(s),R(s)>
  for model: ImplBundle.Model<C,V,F,CR,MR,S,A,R,arity>
  (&code: ImplBundle.Code<C,V,F,CR,MR,S,A,R> -> CodeDiagram.Object<S,A,R,V,ImplBundle.Maps(C,V,F,CR,MR,S,A,R,code)>)

# [proof->req~clafer-mcs-metamodel~1]
law bundle_model_valid:
  for -C: Data
  for -V: Data
  for -F: Data
  for -CR: Data
  for -MR: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -arity: @s: S -> CodeGraph.Shape<A(s),R(s)>
  for model: ImplBundle.Model<C,V,F,CR,MR,S,A,R,arity>
  (&code: ImplBundle.Code<C,V,F,CR,MR,S,A,R> -> ImplBundle.Valid(C,V,F,CR,MR,S,A,R,code))

# [proof->req~clafer-mcs-formulas~1]
law localbinding_row_at:
  for -C: Data
  for +family: BundleFamily.Code<C>
  for +c: C
  for +row: BundleFamily.Row<C>
  for observed: CodeFn.At(C,BundleFamily.Row<C>,BundleFamily.rows(C,family),c,row)
  (ImplLocalBinding.RowAt(C,family,c,row))

# [proof->req~clafer-mcs-formulas~1]
law localbinding_local_valid:
  for -C: Data
  for +family: BundleFamily.Code<C>
  for +c: C
  for +row: BundleFamily.Row<C>
  for +same: ImplLocalBinding.RowAt(C,family,c,row)
  (CodeGraph.Valid(LocalBindingRecipe.Classes(BundleFamily.shape(C,row)),LocalBindingRecipe.Maps(BundleFamily.shape(C,row)),BundleFamily.Classes(C,family,c),BundleFamily.Maps(C,family,c),
      LocalBindingRecipe.graph(BundleFamily.shape(C,row)),BundleRoles.local_graph(C,family,c),ImplLocalBinding.local(C,family,c,row,same)))

# [proof->req~clafer-mcs-formulas~1]
law localbinding_valid:
  for -C: Data
  for -V: Data
  for +family: BundleFamily.Code<C>
  for +roles: BundleRoles.Code<C,V,family>
  for +c: C
  for +row: BundleFamily.Row<C>
  for +same: ImplLocalBinding.RowAt(C,family,c,row)
  for live: BundleRoles.Live(C,V,family,roles)
  (CodeGraph.Valid(LocalBindingRecipe.Classes(BundleFamily.shape(C,row)),LocalBindingRecipe.Maps(BundleFamily.shape(C,row)),V,BundleOccurrence.MapId<C,family>,
      LocalBindingRecipe.graph(BundleFamily.shape(C,row)),BundleRoles.graph(C,V,family,roles),ImplLocalBinding.binding(C,V,family,roles,c,row,same)))

# [proof->req~clafer-mcs-formulas~1]
law local_contains:
  for -C: Data
  for -V: Data
  for +family: BundleFamily.Code<C>
  for +roles: BundleRoles.Code<C,V,family>
  for +c: C
  for +row: BundleFamily.Row<C>
  for +same: ImplLocalBinding.RowAt(C,family,c,row)
  for +original: CodeFormula.Code<LocalBuiltin.Symbol,LocalArity.vertices,LocalArity.edges,LocalBindingRecipe.Classes(BundleFamily.shape(C,row)),LocalBindingRecipe.Maps(BundleFamily.shape(C,row))>
  for member: LocalShapeDeclarations.Entry<BundleFamily.shape(C,row),original>
  (ImplLocal.Entry<C,V,family,roles,c,row,same,CodeFormula.translate(LocalBuiltin.Symbol,LocalArity.vertices,LocalArity.edges,LocalBindingRecipe.Classes(BundleFamily.shape(C,row)),LocalBindingRecipe.Maps(BundleFamily.shape(C,row)),V,BundleOccurrence.MapId<C,family>,original,ImplLocalBinding.binding(C,V,family,roles,c,row,same))>)

# [proof->req~clafer-mcs-formulas~1]
law local_respects:
  for -C: Data
  for -V: Data
  for +family: BundleFamily.Code<C>
  for +roles: BundleRoles.Code<C,V,family>
  for +c: C
  for +row: BundleFamily.Row<C>
  for +same: ImplLocalBinding.RowAt(C,family,c,row)
  for +p: LocalBuiltin.Symbol
  for +first: CodeGraph.Code<LocalArity.vertices(p),LocalArity.edges(p),V,BundleOccurrence.MapId<C,family>>
  for +second: CodeGraph.Code<LocalArity.vertices(p),LocalArity.edges(p),V,BundleOccurrence.MapId<C,family>>
  for equal: CodeGraph.Same(LocalArity.vertices(p),LocalArity.edges(p),V,BundleOccurrence.MapId<C,family>,first,second)
  for member: ImplLocal.declarations(C,V,family,roles,c,row,same,p,first)
  (ImplLocal.declarations(C,V,family,roles,c,row,same,p,second))

# [proof->req~clafer-mcs-formulas~1]
law local_diagram:
  for -C: Data
  for -V: Data
  for +family: BundleFamily.Code<C>
  for +roles: BundleRoles.Code<C,V,family>
  for +c: C
  for +row: BundleFamily.Row<C>
  for +same: ImplLocalBinding.RowAt(C,family,c,row)
  for endpoints: CodeGraph.ShapeValid(V,BundleOccurrence.MapId<C,family>,BundleRoles.graph(C,V,family,roles))
  (CodeDiagram.Object<LocalBuiltin.Symbol,LocalArity.vertices,LocalArity.edges,V,BundleOccurrence.MapId<C,family>>)

# [proof->req~clafer-mcs-formulas~1]
law local_translate_valid:
  for -C: Data
  for -V: Data
  for +family: BundleFamily.Code<C>
  for +roles: BundleRoles.Code<C,V,family>
  for +c: C
  for +row: BundleFamily.Row<C>
  for +same: ImplLocalBinding.RowAt(C,family,c,row)
  for +original: CodeFormula.Code<LocalBuiltin.Symbol,LocalArity.vertices,LocalArity.edges,LocalBindingRecipe.Classes(BundleFamily.shape(C,row)),LocalBindingRecipe.Maps(BundleFamily.shape(C,row))>
  for valid: CodeFormula.Valid(LocalBuiltin.Symbol,LocalArity.vertices,LocalArity.edges,LocalArity.shape,LocalBindingRecipe.Classes(BundleFamily.shape(C,row)),LocalBindingRecipe.Maps(BundleFamily.shape(C,row)),LocalBindingRecipe.graph(BundleFamily.shape(C,row)),original)
  for live: BundleRoles.Live(C,V,family,roles)
  (CodeFormula.Valid(LocalBuiltin.Symbol,LocalArity.vertices,LocalArity.edges,LocalArity.shape,V,BundleOccurrence.MapId<C,family>,BundleRoles.graph(C,V,family,roles),CodeFormula.translate(LocalBuiltin.Symbol,LocalArity.vertices,LocalArity.edges,LocalBindingRecipe.Classes(BundleFamily.shape(C,row)),LocalBindingRecipe.Maps(BundleFamily.shape(C,row)),V,BundleOccurrence.MapId<C,family>,original,ImplLocalBinding.binding(C,V,family,roles,c,row,same))))

# [proof->req~clafer-mcs-formulas~1]
law local_local_declared:
  for -C: Data
  for -V: Data
  for +family: BundleFamily.Code<C>
  for +roles: BundleRoles.Code<C,V,family>
  for +c: C
  for +row: BundleFamily.Row<C>
  for +same: ImplLocalBinding.RowAt(C,family,c,row)
  for +original: CodeFormula.Code<LocalBuiltin.Symbol,LocalArity.vertices,LocalArity.edges,LocalBindingRecipe.Classes(BundleFamily.shape(C,row)),LocalBindingRecipe.Maps(BundleFamily.shape(C,row))>
  for valid: CodeFormula.Valid(LocalBuiltin.Symbol,LocalArity.vertices,LocalArity.edges,LocalArity.shape,LocalBindingRecipe.Classes(BundleFamily.shape(C,row)),LocalBindingRecipe.Maps(BundleFamily.shape(C,row)),LocalBindingRecipe.graph(BundleFamily.shape(C,row)),original)
  for member: LocalShapeDeclarations.Entry<BundleFamily.shape(C,row),original>
  for live: BundleRoles.Live(C,V,family,roles)
  (CodeDiagram.Declared(LocalBuiltin.Symbol,LocalArity.vertices,LocalArity.edges,LocalArity.shape,V,BundleOccurrence.MapId<C,family>,BundleRoles.graph(C,V,family,roles),ImplLocal.declarations(C,V,family,roles,c,row,same),CodeFormula.symbol(LocalBuiltin.Symbol,LocalArity.vertices,LocalArity.edges,V,BundleOccurrence.MapId<C,family>,CodeFormula.translate(LocalBuiltin.Symbol,LocalArity.vertices,LocalArity.edges,LocalBindingRecipe.Classes(BundleFamily.shape(C,row)),LocalBindingRecipe.Maps(BundleFamily.shape(C,row)),V,BundleOccurrence.MapId<C,family>,original,ImplLocalBinding.binding(C,V,family,roles,c,row,same))),CodeFormula.binding(LocalBuiltin.Symbol,LocalArity.vertices,LocalArity.edges,V,BundleOccurrence.MapId<C,family>,CodeFormula.translate(LocalBuiltin.Symbol,LocalArity.vertices,LocalArity.edges,LocalBindingRecipe.Classes(BundleFamily.shape(C,row)),LocalBindingRecipe.Maps(BundleFamily.shape(C,row)),V,BundleOccurrence.MapId<C,family>,original,ImplLocalBinding.binding(C,V,family,roles,c,row,same)))))

# [proof->req~clafer-mcs-formulas~1]
law local_indexed:
  for -C: Data
  for -V: Data
  for +family: BundleFamily.Code<C>
  for +roles: BundleRoles.Code<C,V,family>
  for +c: C
  for +row: BundleFamily.Row<C>
  for +same: ImplLocalBinding.RowAt(C,family,c,row)
  for +item: LocalShapeDeclarations.Declaration<BundleFamily.shape(C,row)>
  for live: BundleRoles.Live(C,V,family,roles)
  (CodeDiagram.Declared(LocalBuiltin.Symbol,LocalArity.vertices,LocalArity.edges,LocalArity.shape,V,BundleOccurrence.MapId<C,family>,BundleRoles.graph(C,V,family,roles),ImplLocal.declarations(C,V,family,roles,c,row,same),CodeFormula.symbol(LocalBuiltin.Symbol,LocalArity.vertices,LocalArity.edges,V,BundleOccurrence.MapId<C,family>,CodeFormula.translate(LocalBuiltin.Symbol,LocalArity.vertices,LocalArity.edges,LocalBindingRecipe.Classes(BundleFamily.shape(C,row)),LocalBindingRecipe.Maps(BundleFamily.shape(C,row)),V,BundleOccurrence.MapId<C,family>,LocalShapeDeclarations.declaration(BundleFamily.shape(C,row),item),ImplLocalBinding.binding(C,V,family,roles,c,row,same))),CodeFormula.binding(LocalBuiltin.Symbol,LocalArity.vertices,LocalArity.edges,V,BundleOccurrence.MapId<C,family>,CodeFormula.translate(LocalBuiltin.Symbol,LocalArity.vertices,LocalArity.edges,LocalBindingRecipe.Classes(BundleFamily.shape(C,row)),LocalBindingRecipe.Maps(BundleFamily.shape(C,row)),V,BundleOccurrence.MapId<C,family>,LocalShapeDeclarations.declaration(BundleFamily.shape(C,row),item),ImplLocalBinding.binding(C,V,family,roles,c,row,same)))))



law candidate_wellformed:
  (ImplWellFormed.WellFormed<Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,Candidate.code()>)

law familyvalidfixture_valid:
  (BundleFamilyValidity.WellFormed<Host.Owner,Host.family()>)

law integrationfixture_valid:
  (ImplBundle.Valid(Host.Owner,Host.Owner,Bool,Host.ClassRef,Host.MapRef,Unit,SourceFixture.vertices,SourceFixture.arrows,IntegrationFixture.code()))

law integrationfixture_model:
  (ImplBundle.Model<Host.Owner,Host.Owner,Bool,Host.ClassRef,Host.MapRef,Unit,SourceFixture.vertices,SourceFixture.arrows,SourceFixture.arity>)

law integrationfixture_retained_code:
  ({IntegrationFixture.retained(IntegrationFixture.model()) == IntegrationFixture.code() : ImplBundle.Code<Host.Owner,Host.Owner,Bool,Host.ClassRef,Host.MapRef,Unit,SourceFixture.vertices,SourceFixture.arrows>})

law integrationfixture_local_declared:
  (CodeDiagram.Declared(LocalBuiltin.Symbol,LocalArity.vertices,LocalArity.edges,LocalArity.shape,Host.Owner,Host.Maps(),SourceFixture.graph(),ImplLocal.declarations(Host.Owner,Host.Owner,Host.family(),Host.roles(),Host.BasicOwner{},IntegrationFixture.row(),IntegrationFixture.row_at()),CodeFormula.symbol(LocalBuiltin.Symbol,LocalArity.vertices,LocalArity.edges,Host.Owner,Host.Maps(),IntegrationFixture.image()),CodeFormula.binding(LocalBuiltin.Symbol,LocalArity.vertices,LocalArity.edges,Host.Owner,Host.Maps(),IntegrationFixture.image())))

law integrationfixture_local_edge:
  (CodeFn.At(Unit,Host.Maps(),CodeGraph.edge_code(LocalArity.Unary,Unit,Host.Owner,Host.Maps(),CodeFormula.binding(LocalBuiltin.Symbol,LocalArity.vertices,LocalArity.edges,Host.Owner,Host.Maps(),IntegrationFixture.image())),Unit{},SourceFixture.first()))

law integrationfixture_local_source:
  (CodeFn.At(LocalArity.Unary,Host.Owner,CodeGraph.vertex_code(LocalArity.Unary,Unit,Host.Owner,Host.Maps(),CodeFormula.binding(LocalBuiltin.Symbol,LocalArity.vertices,LocalArity.edges,Host.Owner,Host.Maps(),IntegrationFixture.image())),LocalArity.Source{},Host.Root{}))

law integrationfixture_local_target:
  (CodeFn.At(LocalArity.Unary,Host.Owner,CodeGraph.vertex_code(LocalArity.Unary,Unit,Host.Owner,Host.Maps(),CodeFormula.binding(LocalBuiltin.Symbol,LocalArity.vertices,LocalArity.edges,Host.Owner,Host.Maps(),IntegrationFixture.image())),LocalArity.Target{},Host.BasicOwner{}))

law sourcefixture_signature:
  (CodeDiagram.Signature<Unit,SourceFixture.vertices,SourceFixture.arrows,SourceFixture.arity>)

law sourcefixture_endpoints:
  (CodeGraph.ShapeValid(Host.Owner,Host.Maps(),SourceFixture.graph()))

law sourcefixture_binding_valid:
  for +repeated: Bool
  for +isolated: Bool
  (CodeGraph.Valid(SourceFixture.Vertex,Bool,Host.Owner,Host.Maps(),SourceFixture.arity(Unit{}),SourceFixture.graph(),SourceFixture.binding(repeated,isolated)))

law sourcefixture_formula_valid:
  for +repeated: Bool
  for +isolated: Bool
  (CodeFormula.Valid(Unit,SourceFixture.vertices,SourceFixture.arrows,SourceFixture.arity,Host.Owner,Host.Maps(),SourceFixture.graph(),SourceFixture.formula(repeated,isolated)))

law sourcefixture_arrows_distinct:
  for same: {SourceFixture.first() == SourceFixture.second() : Host.Maps()}
  (Empty)

law bankfixture_live:
  (CodeFn.Realizes(Bool,CodeFormula.Code<Unit,SourceFixture.vertices,SourceFixture.arrows,Host.Owner,Host.Maps()>,ImplCode.formulas(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,BankFixture.code())))

law bankfixture_bindings:
  (ImplCode.Bindings(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,SourceFixture.arity,SourceFixture.graph(),BankFixture.code()))

law bankfixture_admission:
  (ImplBank.Admission(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,SourceFixture.arity,SourceFixture.graph(),BankFixture.code()))

law bagfixture_box:
  for -L: Data
  for -K: Data
  for -E: Data
  for +left: CodeFn.Code<L,E>
  for +right: CodeFn.Code<K,E>
  for proof: ImplBag.Bijection<L,K,E,left,right>
  (ImplBag.Bijection<Box.Box<L>,Box.Box<K>,E,BagFixture.lift(L,E,left),BagFixture.lift(K,E,right)>)

law movedfixture_live:
  (CodeFn.Realizes(Bool,CodeFormula.Code<Unit,SourceFixture.vertices,SourceFixture.arrows,Host.Owner,Host.Maps()>,ImplCode.formulas(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,MovedFixture.code())))

law movedfixture_bindings:
  (ImplCode.Bindings(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,SourceFixture.arity,SourceFixture.graph(),MovedFixture.code()))

law movedfixture_admission:
  (ImplBank.Admission(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,SourceFixture.arity,SourceFixture.graph(),MovedFixture.code()))

law movedfixture_same_bag:
  (ImplArguments.SameBag(Unit,SourceFixture.vertices,SourceFixture.arrows,Host.Owner,Host.Maps(),MovedFixture.formula(False{}),MovedFixture.formula(True{})))

law movedfixture_rejected:
  for key: ImplWellFormed.LiteralKey(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,MovedFixture.code())
  (Empty)

law candidate_bindings_at:
  for +choice: Bool
  (ImplCode.Bindings(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,SourceFixture.arity,SourceFixture.graph(),Candidate.code_at(choice)))

law candidate_owners_retained:
  for +choice: Bool
  (CodeFn.Same(Bool,Host.Owner,ImplCode.owners(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,Candidate.code_at(choice)),ImplCode.owners(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,BankFixture.code())))

law candidate_admission_at:
  for +choice: Bool
  (ImplBank.Admission(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,SourceFixture.arity,SourceFixture.graph(),Candidate.code_at(choice)))

law permutationfixture_valid:
  (CodeGraph.Valid(SourceFixture.Vertex,Bool,Host.Owner,Host.Maps(),SourceFixture.arity(Unit{}),SourceFixture.graph(),PermutationFixture.binding()))

law permutationfixture_swapped_valid:
  (CodeGraph.Valid(SourceFixture.Vertex,Bool,Host.Owner,Host.Maps(),SourceFixture.arity(Unit{}),SourceFixture.graph(),PermutationFixture.swapped()))

law permutationfixture_bag:
  (ImplBag.Bijection<Bool,Bool,Host.Maps(),CodeFn.Code{SourceFixture.edge},CodeFn.Code{x => SourceFixture.edge(Bool.not(x))}>)

law permutationfixture_same_bag:
  (ImplArguments.SameBag(Unit,SourceFixture.vertices,SourceFixture.arrows,Host.Owner,Host.Maps(),PermutationFixture.formula(),PermutationFixture.swapped_formula()))

law permutationfixture_not_indexed:
  for same: CodeFn.Same(Bool,Host.Maps(),CodeFn.Code{SourceFixture.edge},CodeFn.Code{x => SourceFixture.edge(Bool.not(x))})
  (Empty)

law permutationfixture_admission:
  (ImplBank.Admission(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,SourceFixture.arity,SourceFixture.graph(),PermutationFixture.code()))

law permutationfixture_rejected:
  for key: ImplWellFormed.LiteralKey(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,PermutationFixture.code())
  (Empty)

law positivefixture_different_forward:
  for bag: ImplArguments.SameBag(Unit,SourceFixture.vertices,SourceFixture.arrows,Host.Owner,Host.Maps(),BankFixture.formula(False{}),BankFixture.formula(True{}))
  (Empty)

law positivefixture_different_backward:
  for bag: ImplArguments.SameBag(Unit,SourceFixture.vertices,SourceFixture.arrows,Host.Owner,Host.Maps(),BankFixture.formula(True{}),BankFixture.formula(False{}))
  (Empty)

law positivefixture_key:
  for +i: Bool
  for +j: Bool
  for symbols: {Unit{} == Unit{} : Unit}
  for bag: ImplArguments.SameBag(Unit,SourceFixture.vertices,SourceFixture.arrows,Host.Owner,Host.Maps(),BankFixture.formula(i),BankFixture.formula(j))
  ({i == j : Bool})

law positivefixture_total:
  (ImplWellFormed.TotalArgs(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,BankFixture.code()))

law positivefixture_valid:
  (ImplWellFormed.WellFormed<Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,BankFixture.code()>)

law zerofixture_valid:
  (CodeFormula.Valid(Unit,ZeroFixture.vertices,ZeroFixture.arrows,ZeroFixture.arity,Host.Owner,Host.Maps(),SourceFixture.graph(),ZeroFixture.formula()))

law zerofixture_admission:
  (ImplBank.Admission(Host.Owner,Host.Owner,Host.Maps(),Unit,Unit,ZeroFixture.vertices,ZeroFixture.arrows,ZeroFixture.arity,SourceFixture.graph(),ZeroFixture.code()))

law zerofixture_no_argument:
  for arg: ImplArguments.Args(Unit,ZeroFixture.vertices,ZeroFixture.arrows,Host.Owner,Host.Maps(),ZeroFixture.formula())
  (Empty)

law zerofixture_literal_key:
  (ImplWellFormed.LiteralKey(Host.Owner,Host.Owner,Host.Maps(),Unit,Unit,ZeroFixture.vertices,ZeroFixture.arrows,ZeroFixture.code()))

law zerofixture_rejected:
  for valid: ImplWellFormed.WellFormed<Host.Owner,Host.Owner,Host.Maps(),Unit,Unit,ZeroFixture.vertices,ZeroFixture.arrows,ZeroFixture.code()>
  (Empty)

law zerofixture_total_rejected:
  for total: ImplWellFormed.TotalArgs(Host.Owner,Host.Owner,Host.Maps(),Unit,Unit,ZeroFixture.vertices,ZeroFixture.arrows,ZeroFixture.code())
  (Empty)

law evaluationfixture_occurrences_complete:
  for +formula: CodeFormula.Code<Unit,SourceFixture.vertices,SourceFixture.arrows,Host.Owner,Host.Maps()>
  for +arg: ImplArguments.Args(Unit,SourceFixture.vertices,SourceFixture.arrows,Host.Owner,Host.Maps(),formula)
  (Either<&2,&2,{arg == EvaluationFixture.occurrence(formula,False{}) : ImplArguments.Args(Unit,SourceFixture.vertices,SourceFixture.arrows,Host.Owner,Host.Maps(),formula)},{arg == EvaluationFixture.occurrence(formula,True{}) : ImplArguments.Args(Unit,SourceFixture.vertices,SourceFixture.arrows,Host.Owner,Host.Maps(),formula)}>)

law isolatedfixture_respects:
  for +first: CodeFormula.Code<Unit,SourceFixture.vertices,SourceFixture.arrows,Host.Owner,Host.Maps()>
  for +second: CodeFormula.Code<Unit,SourceFixture.vertices,SourceFixture.arrows,Host.Owner,Host.Maps()>
  for same: CodeFormula.Same(Unit,SourceFixture.vertices,SourceFixture.arrows,Host.Owner,Host.Maps(),first,second)
  (CodeFn.Same(Unit,Host.Owner,IsolatedFixture.observation(first),IsolatedFixture.observation(second)))

law isolatedfixture_different:
  for same: CodeFormula.Same(Unit,SourceFixture.vertices,SourceFixture.arrows,Host.Owner,Host.Maps(),MovedFixture.formula(False{}),MovedFixture.formula(True{}))
  (Empty)

law fixture_repeated_images:
  ({EvaluationFixture.evaluate(BankFixture.formula(False{}),SourceFixture.formula_valid(False{},False{}),False{}) == EvaluationFixture.evaluate(BankFixture.formula(False{}),SourceFixture.formula_valid(False{},False{}),True{}) : Host.Maps()})

law fixture_occurrences_distinct:
  for +formula: CodeFormula.Code<Unit,SourceFixture.vertices,SourceFixture.arrows,Host.Owner,Host.Maps()>
  for same: {EvaluationFixture.occurrence(formula,False{}) == EvaluationFixture.occurrence(formula,True{}) : ImplArguments.Args(Unit,SourceFixture.vertices,SourceFixture.arrows,Host.Owner,Host.Maps(),formula)}
  (Empty)

law fixture_permutation_image:
  ({Fixture.image(PermutationFixture.same_bag()) == True{} : Bool})

law fixture_declared:
  for +id: Bool
  (CodeDiagram.Declared(Unit,SourceFixture.vertices,SourceFixture.arrows,SourceFixture.arity,Host.Owner,Host.Maps(),SourceFixture.graph(),ImplCode.Member(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,BankFixture.code()),Unit{},SourceFixture.binding(id,id)))

law fixture_wrong_isolated_not_declared:
  for member: ImplCode.Member(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,BankFixture.code(),Unit{},SourceFixture.binding(False{},True{}))
  (Empty)

law observations:
  ({Comparison.main() == [1n,2n,1n,1n,1n,0n,0n,1n,0n,1n,1n] : List<&2,Nat>})
