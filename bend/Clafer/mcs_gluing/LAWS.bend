import Base
import ./Code.bend as ImplCode
import ../mcs_family/Family.bend as CodeFamily
import ../mcs_family/Occurrence.bend as CodeOccurrence
import ../mcs_family/Roles.bend as CodeRoles
import ../mcs_labels/Code.bend as CodeLabels
import ../../DPGraph/semantic/Function.bend as CodeFn
import ../../DPGraph/semantic/Graph.bend as CodeGraph
import ../../DPGraph/referent/Image.bend as CodeImage
import ./Endpoints.bend as ImplEndpoints
import ./Translate.bend as ImplTranslate
import ../mcs_formulas/Code.bend as TranslateBankCode
import ../mcs_formulas/Bank.bend as TranslateBank
import ../../FormalCD/vocabulary/Formula.bend as TranslateFormula
import ../../DPGraph/semantic/Diagram.bend as TranslateDiagram
import ./Declarations.bend as ImplDeclarations
import ../../DPGraph/ambient/Vertex.bend as Box
import ../../DPGraph/isomorphism/Iso.bend as Relation
import ../../DPGraph/referent/Graph.bend as Used
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/signature/Index.bend as Index
import ../../FormalCD/structure/Name.bend as Name
import ../mcs_family/Canonical.bend as Canonical
import ../mcs_family/PositiveFixture.bend as LogicFamily
import ../mcs_family/Rank.bend as Rank
import ../mcs_family/Reference.bend as Reference
import ../mcs_family/WellFormed.bend as WF
import ../mcs_formulas/Arguments.bend as Arguments
import ../mcs_formulas/Bag.bend as Bag
import ../mcs_formulas/Bundle.bend as Bundle
import ../mcs_formulas/WellFormed.bend as WF2
import ../mcs_labels/Expected.bend as Expected
import ../mcs_labels/Naming.bend as Naming
import ../shape/Roles.bend as Local
import ../shape/Slots.bend as Slots
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ./BankFixture.bend as BankFixture
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./FamilyNamingFixture.bend as FamilyNamingFixture
import ./Fixture.bend as Fixture
import ./ImageFixture.bend as ImageFixture
import ./LabelFixture.bend as LabelFixture
import ./SourceFixture.bend as SourceFixture
import ./TranslationFixture.bend as TranslationFixture


# Exact used referent identities and complete formula declaration images.
# [proof->req~clafer-gluing-identity~1]
law code_label_valid:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for -UV: Data
  for -UE: Data
  for +family: CodeFamily.Code<C>
  for +roles: CodeRoles.Code<C,V,family>
  for +labels: CodeLabels.Code<V,CodeOccurrence.MapId<C,family>,CR,MR>
  for +code: ImplCode.Code<C,V,CR,MR,UV,UE,family>
  for inputs: ImplCode.Inputs(C,V,CR,MR,UV,UE,family,roles,labels,code)
  (CodeGraph.Valid(V,CodeOccurrence.MapId<C,family>,UV,UE,CodeRoles.graph(C,V,family,roles),ImplCode.graph(C,V,CR,MR,UV,UE,family,roles,code),ImplCode.label(C,V,CR,MR,UV,UE,family,code)))

# [proof->req~clafer-gluing-identity~1]
law code_graph_valid:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for -UV: Data
  for -UE: Data
  for +family: CodeFamily.Code<C>
  for +roles: CodeRoles.Code<C,V,family>
  for +code: ImplCode.Code<C,V,CR,MR,UV,UE,family>
  for original: CodeRoles.Endpoints(C,V,family,roles)
  for source_representatives: CodeFn.Realizes(UE,CodeOccurrence.MapId<C,family>,CodeImage.representative(CodeOccurrence.MapId<C,family>,MR,UE,ImplCode.maps(C,V,CR,MR,UV,UE,family,code)))
  for target_representatives: CodeFn.Realizes(UE,CodeOccurrence.MapId<C,family>,CodeImage.representative(CodeOccurrence.MapId<C,family>,MR,UE,ImplCode.maps(C,V,CR,MR,UV,UE,family,code)))
  for source_labels: CodeFn.Realizes(V,UV,CodeImage.label(V,CR,UV,ImplCode.classes(C,V,CR,MR,UV,UE,family,code)))
  for target_labels: CodeFn.Realizes(V,UV,CodeImage.label(V,CR,UV,ImplCode.classes(C,V,CR,MR,UV,UE,family,code)))
  (CodeGraph.ShapeValid(UV,UE,ImplCode.graph(C,V,CR,MR,UV,UE,family,roles,code)))

# [proof->req~clafer-gluing-identity~1]
law identity_class_forward:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for -UV: Data
  for -UE: Data
  for +family: CodeFamily.Code<C>
  for +labels: CodeLabels.Code<V,CodeOccurrence.MapId<C,family>,CR,MR>
  for +code: ImplCode.Code<C,V,CR,MR,UV,UE,family>
  for valid: CodeImage.Valid<V,CR,UV,CodeLabels.class_referents(V,CodeOccurrence.MapId<C,family>,CR,MR,labels),ImplCode.classes(C,V,CR,MR,UV,UE,family,code)>
  for +x: V
  for +y: V
  for same: CodeImage.Same(V,UV,CodeImage.label(V,CR,UV,ImplCode.classes(C,V,CR,MR,UV,UE,family,code)),x,y)
  (CodeImage.Same(V,CR,CodeLabels.class_referents(V,CodeOccurrence.MapId<C,family>,CR,MR,labels),x,y))

# [proof->req~clafer-gluing-identity~1]
law identity_class_backward:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for -UV: Data
  for -UE: Data
  for +family: CodeFamily.Code<C>
  for +labels: CodeLabels.Code<V,CodeOccurrence.MapId<C,family>,CR,MR>
  for +code: ImplCode.Code<C,V,CR,MR,UV,UE,family>
  for valid: CodeImage.Valid<V,CR,UV,CodeLabels.class_referents(V,CodeOccurrence.MapId<C,family>,CR,MR,labels),ImplCode.classes(C,V,CR,MR,UV,UE,family,code)>
  for +x: V
  for +y: V
  for same: CodeImage.Same(V,CR,CodeLabels.class_referents(V,CodeOccurrence.MapId<C,family>,CR,MR,labels),x,y)
  (CodeImage.Same(V,UV,CodeImage.label(V,CR,UV,ImplCode.classes(C,V,CR,MR,UV,UE,family,code)),x,y))

# [proof->req~clafer-gluing-identity~1]
law identity_class_surjective:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for -UV: Data
  for -UE: Data
  for +family: CodeFamily.Code<C>
  for +labels: CodeLabels.Code<V,CodeOccurrence.MapId<C,family>,CR,MR>
  for +code: ImplCode.Code<C,V,CR,MR,UV,UE,family>
  for valid: CodeImage.Valid<V,CR,UV,CodeLabels.class_referents(V,CodeOccurrence.MapId<C,family>,CR,MR,labels),ImplCode.classes(C,V,CR,MR,UV,UE,family,code)>
  (@+used: UV -> &original: V -> CodeImage.EqAt(V,UV,CodeImage.label(V,CR,UV,ImplCode.classes(C,V,CR,MR,UV,UE,family,code)),original,used))

# [proof->req~clafer-gluing-identity~1]
law identity_map_forward:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for -UV: Data
  for -UE: Data
  for +family: CodeFamily.Code<C>
  for +labels: CodeLabels.Code<V,CodeOccurrence.MapId<C,family>,CR,MR>
  for +code: ImplCode.Code<C,V,CR,MR,UV,UE,family>
  for valid: CodeImage.Valid<CodeOccurrence.MapId<C,family>,MR,UE,CodeLabels.map_referents(V,CodeOccurrence.MapId<C,family>,CR,MR,labels),ImplCode.maps(C,V,CR,MR,UV,UE,family,code)>
  for +x: CodeOccurrence.MapId<C,family>
  for +y: CodeOccurrence.MapId<C,family>
  for same: CodeImage.Same(CodeOccurrence.MapId<C,family>,UE,CodeImage.label(CodeOccurrence.MapId<C,family>,MR,UE,ImplCode.maps(C,V,CR,MR,UV,UE,family,code)),x,y)
  (CodeImage.Same(CodeOccurrence.MapId<C,family>,MR,CodeLabels.map_referents(V,CodeOccurrence.MapId<C,family>,CR,MR,labels),x,y))

# [proof->req~clafer-gluing-identity~1]
law identity_map_backward:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for -UV: Data
  for -UE: Data
  for +family: CodeFamily.Code<C>
  for +labels: CodeLabels.Code<V,CodeOccurrence.MapId<C,family>,CR,MR>
  for +code: ImplCode.Code<C,V,CR,MR,UV,UE,family>
  for valid: CodeImage.Valid<CodeOccurrence.MapId<C,family>,MR,UE,CodeLabels.map_referents(V,CodeOccurrence.MapId<C,family>,CR,MR,labels),ImplCode.maps(C,V,CR,MR,UV,UE,family,code)>
  for +x: CodeOccurrence.MapId<C,family>
  for +y: CodeOccurrence.MapId<C,family>
  for same: CodeImage.Same(CodeOccurrence.MapId<C,family>,MR,CodeLabels.map_referents(V,CodeOccurrence.MapId<C,family>,CR,MR,labels),x,y)
  (CodeImage.Same(CodeOccurrence.MapId<C,family>,UE,CodeImage.label(CodeOccurrence.MapId<C,family>,MR,UE,ImplCode.maps(C,V,CR,MR,UV,UE,family,code)),x,y))

# [proof->req~clafer-gluing-identity~1]
law identity_map_surjective:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for -UV: Data
  for -UE: Data
  for +family: CodeFamily.Code<C>
  for +labels: CodeLabels.Code<V,CodeOccurrence.MapId<C,family>,CR,MR>
  for +code: ImplCode.Code<C,V,CR,MR,UV,UE,family>
  for valid: CodeImage.Valid<CodeOccurrence.MapId<C,family>,MR,UE,CodeLabels.map_referents(V,CodeOccurrence.MapId<C,family>,CR,MR,labels),ImplCode.maps(C,V,CR,MR,UV,UE,family,code)>
  (@+used: UE -> &original: CodeOccurrence.MapId<C,family> -> CodeImage.EqAt(CodeOccurrence.MapId<C,family>,UE,CodeImage.label(CodeOccurrence.MapId<C,family>,MR,UE,ImplCode.maps(C,V,CR,MR,UV,UE,family,code)),original,used))

# [proof->req~clafer-gluing-identity~1]
law endpoints_label:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for -UV: Data
  for -UE: Data
  for +family: CodeFamily.Code<C>
  for +roles: CodeRoles.Code<C,V,family>
  for +labels: CodeLabels.Code<V,CodeOccurrence.MapId<C,family>,CR,MR>
  for +code: ImplCode.Code<C,V,CR,MR,UV,UE,family>
  for inputs: ImplCode.Inputs(C,V,CR,MR,UV,UE,family,roles,labels,code)
  for +x: CodeOccurrence.MapId<C,family>
  (ImplEndpoints.Equations(V,CodeOccurrence.MapId<C,family>,UV,UE,CodeRoles.graph(C,V,family,roles),ImplCode.graph(C,V,CR,MR,UV,UE,family,roles,code),ImplCode.label(C,V,CR,MR,UV,UE,family,code),x))

# [proof->req~clafer-gluing-identity~1]
law endpoints_labeled_forward:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for -UV: Data
  for -UE: Data
  for +family: CodeFamily.Code<C>
  for +roles: CodeRoles.Code<C,V,family>
  for +labels: CodeLabels.Code<V,CodeOccurrence.MapId<C,family>,CR,MR>
  for +code: ImplCode.Code<C,V,CR,MR,UV,UE,family>
  for valid: CodeImage.Valid<CodeOccurrence.MapId<C,family>,MR,UE,CodeLabels.map_referents(V,CodeOccurrence.MapId<C,family>,CR,MR,labels),ImplCode.maps(C,V,CR,MR,UV,UE,family,code)>
  for +x: CodeOccurrence.MapId<C,family>
  for +y: CodeOccurrence.MapId<C,family>
  for same: ImplEndpoints.FullSame(UV,CodeOccurrence.MapId<C,family>,UE,ImplCode.graph(C,V,CR,MR,UV,UE,family,roles,code),CodeImage.label(CodeOccurrence.MapId<C,family>,MR,UE,ImplCode.maps(C,V,CR,MR,UV,UE,family,code)),x,y)
  (CodeImage.Same(CodeOccurrence.MapId<C,family>,MR,CodeLabels.map_referents(V,CodeOccurrence.MapId<C,family>,CR,MR,labels),x,y))

# [proof->req~clafer-gluing-identity~1]
law endpoints_labeled_backward:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for -UV: Data
  for -UE: Data
  for +family: CodeFamily.Code<C>
  for +roles: CodeRoles.Code<C,V,family>
  for +labels: CodeLabels.Code<V,CodeOccurrence.MapId<C,family>,CR,MR>
  for +code: ImplCode.Code<C,V,CR,MR,UV,UE,family>
  for valid: CodeImage.Valid<CodeOccurrence.MapId<C,family>,MR,UE,CodeLabels.map_referents(V,CodeOccurrence.MapId<C,family>,CR,MR,labels),ImplCode.maps(C,V,CR,MR,UV,UE,family,code)>
  for +x: CodeOccurrence.MapId<C,family>
  for +y: CodeOccurrence.MapId<C,family>
  for same: CodeImage.Same(CodeOccurrence.MapId<C,family>,MR,CodeLabels.map_referents(V,CodeOccurrence.MapId<C,family>,CR,MR,labels),x,y)
  (ImplEndpoints.FullSame(UV,CodeOccurrence.MapId<C,family>,UE,ImplCode.graph(C,V,CR,MR,UV,UE,family,roles,code),CodeImage.label(CodeOccurrence.MapId<C,family>,MR,UE,ImplCode.maps(C,V,CR,MR,UV,UE,family,code)),x,y))

# [proof->req~clafer-gluing-declarations~1]
law translate_same:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -W: Data
  for -H: Data
  for +first: TranslateFormula.Code<S,A,R,V,E>
  for +second: TranslateFormula.Code<S,A,R,V,E>
  for +map: CodeGraph.Code<V,E,W,H>
  for equal: TranslateFormula.Same(S,A,R,V,E,first,second)
  (TranslateFormula.Same(S,A,R,W,H,TranslateFormula.translate(S,A,R,V,E,W,H,first,map),TranslateFormula.translate(S,A,R,V,E,W,H,second,map)))

# [proof->req~clafer-gluing-declarations~1]
law translate_contains:
  for -C: Data
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -W: Data
  for -H: Data
  for +bank: TranslateBankCode.Code<C,V,E,F,S,A,R>
  for +map: CodeGraph.Code<V,E,W,H>
  for +p: S
  for +binding: CodeGraph.Code<A(p),R(p),V,E>
  for member: TranslateBankCode.Member(C,V,E,F,S,A,R,bank,p,binding)
  (TranslateBankCode.Member(C,W,H,F,S,A,R,ImplTranslate.code(C,V,E,F,S,A,R,W,H,bank,map),p,CodeGraph.compose(A(p),R(p),V,E,W,H,binding,map)))

# [proof->req~clafer-gluing-declarations~1]
law translate_observed:
  for -C: Data
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -W: Data
  for -H: Data
  for +bank: TranslateBankCode.Code<C,V,E,F,S,A,R>
  for +map: CodeGraph.Code<V,E,W,H>
  for +id: F
  for +actual: TranslateFormula.Code<S,A,R,V,E>
  for value: CodeFn.At(F,TranslateFormula.Code<S,A,R,V,E>,TranslateBankCode.formulas(C,V,E,F,S,A,R,bank),id,actual)
  (CodeFn.At(F,TranslateFormula.Code<S,A,R,W,H>,TranslateBankCode.formulas(C,W,H,F,S,A,R,ImplTranslate.code(C,V,E,F,S,A,R,W,H,bank,map)),id,TranslateFormula.translate(S,A,R,V,E,W,H,actual,map)))

# [proof->req~clafer-gluing-declarations~1]
law translate_formula_valid:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> CodeGraph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -W: Data
  for -H: Data
  for +source: CodeGraph.Shape<V,E>
  for +target: CodeGraph.Shape<W,H>
  for +map: CodeGraph.Code<V,E,W,H>
  for signature: TranslateDiagram.Signature<S,A,R,arity>
  for valid_map: CodeGraph.Valid(V,E,W,H,source,target,map)
  for +formula: TranslateFormula.Code<S,A,R,V,E>
  for valid: TranslateFormula.Valid(S,A,R,arity,V,E,source,formula)
  (TranslateFormula.Valid(S,A,R,arity,W,H,target,TranslateFormula.translate(S,A,R,V,E,W,H,formula,map)))

# [proof->req~clafer-gluing-declarations~1]
law translate_preserves:
  for -C: Data
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> CodeGraph.Shape<A(p),R(p)>
  for -W: Data
  for -H: Data
  for +bank: TranslateBankCode.Code<C,V,E,F,S,A,R>
  for +source: CodeGraph.Shape<V,E>
  for +target: CodeGraph.Shape<W,H>
  for +map: CodeGraph.Code<V,E,W,H>
  for signature: TranslateDiagram.Signature<S,A,R,arity>
  for valid_map: CodeGraph.Valid(V,E,W,H,source,target,map)
  for +p: S
  for +binding: CodeGraph.Code<A(p),R(p),V,E>
  for declared: TranslateDiagram.Declared(S,A,R,arity,V,E,source,TranslateBankCode.Member(C,V,E,F,S,A,R,bank),p,binding)
  (TranslateDiagram.Declared(S,A,R,arity,W,H,target,TranslateBankCode.Member(C,W,H,F,S,A,R,ImplTranslate.code(C,V,E,F,S,A,R,W,H,bank,map)),p,CodeGraph.compose(A(p),R(p),V,E,W,H,binding,map)))

# [proof->req~clafer-gluing-declarations~1]
law translate_hom:
  for -C: Data
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> CodeGraph.Shape<A(p),R(p)>
  for -W: Data
  for -H: Data
  for +bank: TranslateBankCode.Code<C,V,E,F,S,A,R>
  for +source: CodeGraph.Shape<V,E>
  for +target: CodeGraph.Shape<W,H>
  for +map: CodeGraph.Code<V,E,W,H>
  for signature: TranslateDiagram.Signature<S,A,R,arity>
  for valid_map: CodeGraph.Valid(V,E,W,H,source,target,map)
  for preservation_map: CodeGraph.Valid(V,E,W,H,source,target,map)
  (TranslateDiagram.Hom<S,A,R,arity,V,E,W,H,source,target,TranslateBankCode.Member(C,V,E,F,S,A,R,bank),TranslateBankCode.Member(C,W,H,F,S,A,R,ImplTranslate.code(C,V,E,F,S,A,R,W,H,bank,map))>)

# [proof->req~clafer-gluing-declarations~1]
law translate_admission:
  for -C: Data
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> CodeGraph.Shape<A(p),R(p)>
  for -W: Data
  for -H: Data
  for +bank: TranslateBankCode.Code<C,V,E,F,S,A,R>
  for +source: CodeGraph.Shape<V,E>
  for +target: CodeGraph.Shape<W,H>
  for +map: CodeGraph.Code<V,E,W,H>
  for signature: TranslateDiagram.Signature<S,A,R,arity>
  for valid_map: CodeGraph.Valid(V,E,W,H,source,target,map)
  for admitted: TranslateBank.Admission(C,V,E,F,S,A,R,arity,source,bank)
  (TranslateBank.Admission(C,W,H,F,S,A,R,arity,target,ImplTranslate.code(C,V,E,F,S,A,R,W,H,bank,map)))

# [proof->req~clafer-gluing-declarations~1]
law translate_of_preimage:
  for -C: Data
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -W: Data
  for -H: Data
  for +bank: TranslateBankCode.Code<C,V,E,F,S,A,R>
  for +map: CodeGraph.Code<V,E,W,H>
  for +p: S
  for +binding: CodeGraph.Code<A(p),R(p),W,H>
  for preimage: ImplTranslate.Preimage<C,V,E,F,S,A,R,W,H,bank,map,TranslateFormula.Formula{p,binding}>
  (TranslateBankCode.Member(C,W,H,F,S,A,R,ImplTranslate.code(C,V,E,F,S,A,R,W,H,bank,map),p,binding))

# [proof->req~clafer-gluing-declarations~1]
law translate_to_preimage:
  for -C: Data
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -W: Data
  for -H: Data
  for +bank: TranslateBankCode.Code<C,V,E,F,S,A,R>
  for +map: CodeGraph.Code<V,E,W,H>
  for +p: S
  for +binding: CodeGraph.Code<A(p),R(p),W,H>
  for original: CodeFn.Realizes(F,TranslateFormula.Code<S,A,R,V,E>,TranslateBankCode.formulas(C,V,E,F,S,A,R,bank))
  for member: TranslateBankCode.Member(C,W,H,F,S,A,R,ImplTranslate.code(C,V,E,F,S,A,R,W,H,bank,map),p,binding)
  (ImplTranslate.Preimage<C,V,E,F,S,A,R,W,H,bank,map,TranslateFormula.Formula{p,binding}>)

# [proof->req~clafer-gluing-declarations~1]
law translate_vertices:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -W: Data
  for -H: Data
  for +p: S
  for +binding: CodeGraph.Code<A(p),R(p),V,E>
  for +map: CodeGraph.Code<V,E,W,H>
  (CodeFn.Same(A(p),W,CodeGraph.vertex_code(A(p),R(p),W,H,TranslateFormula.binding(S,A,R,W,H,TranslateFormula.translate(S,A,R,V,E,W,H,TranslateFormula.Formula{p,binding},map))),
      CodeFn.compose(A(p),V,W,CodeGraph.vertex_code(A(p),R(p),V,E,binding),CodeGraph.vertex_code(V,E,W,H,map))))

# [proof->req~clafer-gluing-declarations~1]
law translate_arrows:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -W: Data
  for -H: Data
  for +p: S
  for +binding: CodeGraph.Code<A(p),R(p),V,E>
  for +map: CodeGraph.Code<V,E,W,H>
  (CodeFn.Same(R(p),H,CodeGraph.edge_code(A(p),R(p),W,H,TranslateFormula.binding(S,A,R,W,H,TranslateFormula.translate(S,A,R,V,E,W,H,TranslateFormula.Formula{p,binding},map))),
      CodeFn.compose(R(p),E,H,CodeGraph.edge_code(A(p),R(p),V,E,binding),CodeGraph.edge_code(V,E,W,H,map))))

# [proof->req~clafer-gluing-declarations~1]
law translate_owners:
  for -C: Data
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -W: Data
  for -H: Data
  for +bank: TranslateBankCode.Code<C,V,E,F,S,A,R>
  for +map: CodeGraph.Code<V,E,W,H>
  (CodeFn.Same(F,C,TranslateBankCode.owners(C,W,H,F,S,A,R,ImplTranslate.code(C,V,E,F,S,A,R,W,H,bank,map)),TranslateBankCode.owners(C,V,E,F,S,A,R,bank)))

# [proof->req~clafer-gluing-declarations~1]
law declarations_diagram:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for -UV: Data
  for -UE: Data
  for -F: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for +family: CodeFamily.Code<C>
  for +roles: CodeRoles.Code<C,V,family>
  for +labels: CodeLabels.Code<V,CodeOccurrence.MapId<C,family>,CR,MR>
  for +code: ImplCode.Code<C,V,CR,MR,UV,UE,family>
  for +original: TranslateBankCode.Code<C,V,CodeOccurrence.MapId<C,family>,F,S,A,R>
  for endpoints: CodeGraph.ShapeValid(UV,UE,ImplCode.graph(C,V,CR,MR,UV,UE,family,roles,code))
  (TranslateDiagram.Object<S,A,R,UV,UE>)

# [proof->req~clafer-gluing-declarations~1]
law declarations_admission:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for -UV: Data
  for -UE: Data
  for -F: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> CodeGraph.Shape<A(p),R(p)>
  for +family: CodeFamily.Code<C>
  for +roles: CodeRoles.Code<C,V,family>
  for +labels: CodeLabels.Code<V,CodeOccurrence.MapId<C,family>,CR,MR>
  for +code: ImplCode.Code<C,V,CR,MR,UV,UE,family>
  for +original: TranslateBankCode.Code<C,V,CodeOccurrence.MapId<C,family>,F,S,A,R>
  for signature: TranslateDiagram.Signature<S,A,R,arity>
  for inputs: ImplCode.Inputs(C,V,CR,MR,UV,UE,family,roles,labels,code)
  for admitted: TranslateBank.Admission(C,V,CodeOccurrence.MapId<C,family>,F,S,A,R,arity,CodeRoles.graph(C,V,family,roles),original)
  (TranslateBank.Admission(C,UV,UE,F,S,A,R,arity,ImplCode.graph(C,V,CR,MR,UV,UE,family,roles,code),ImplDeclarations.bank(C,V,CR,MR,UV,UE,F,S,A,R,family,roles,labels,code,original)))

# [proof->req~clafer-gluing-declarations~1]
law declarations_label_hom:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for -UV: Data
  for -UE: Data
  for -F: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> CodeGraph.Shape<A(p),R(p)>
  for +family: CodeFamily.Code<C>
  for +roles: CodeRoles.Code<C,V,family>
  for +labels: CodeLabels.Code<V,CodeOccurrence.MapId<C,family>,CR,MR>
  for +code: ImplCode.Code<C,V,CR,MR,UV,UE,family>
  for +original: TranslateBankCode.Code<C,V,CodeOccurrence.MapId<C,family>,F,S,A,R>
  for signature: TranslateDiagram.Signature<S,A,R,arity>
  for inputs: ImplCode.Inputs(C,V,CR,MR,UV,UE,family,roles,labels,code)
  for preservation_inputs: ImplCode.Inputs(C,V,CR,MR,UV,UE,family,roles,labels,code)
  (TranslateDiagram.Hom<S,A,R,arity,V,CodeOccurrence.MapId<C,family>,UV,UE,CodeRoles.graph(C,V,family,roles),ImplCode.graph(C,V,CR,MR,UV,UE,family,roles,code),TranslateBankCode.Member(C,V,CodeOccurrence.MapId<C,family>,F,S,A,R,original),TranslateBankCode.Member(C,UV,UE,F,S,A,R,ImplDeclarations.bank(C,V,CR,MR,UV,UE,F,S,A,R,family,roles,labels,code,original))>)

# [proof->req~clafer-gluing-declarations~1]
law declarations_declared_image:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for -UV: Data
  for -UE: Data
  for -F: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for +family: CodeFamily.Code<C>
  for +roles: CodeRoles.Code<C,V,family>
  for +labels: CodeLabels.Code<V,CodeOccurrence.MapId<C,family>,CR,MR>
  for +code: ImplCode.Code<C,V,CR,MR,UV,UE,family>
  for +original: TranslateBankCode.Code<C,V,CodeOccurrence.MapId<C,family>,F,S,A,R>
  for +p: S
  for +binding: CodeGraph.Code<A(p),R(p),UV,UE>
  for values: CodeFn.Realizes(F,TranslateFormula.Code<S,A,R,V,CodeOccurrence.MapId<C,family>>,TranslateBankCode.formulas(C,V,CodeOccurrence.MapId<C,family>,F,S,A,R,original))
  for member: TranslateBankCode.Member(C,UV,UE,F,S,A,R,ImplDeclarations.bank(C,V,CR,MR,UV,UE,F,S,A,R,family,roles,labels,code,original),p,binding)
  (ImplTranslate.Preimage<C,V,CodeOccurrence.MapId<C,family>,F,S,A,R,UV,UE,original,ImplCode.label(C,V,CR,MR,UV,UE,family,code),TranslateFormula.Formula{p,binding}>)

# [proof->req~clafer-gluing-declarations~1]
law declarations_image_declared:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for -UV: Data
  for -UE: Data
  for -F: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for +family: CodeFamily.Code<C>
  for +roles: CodeRoles.Code<C,V,family>
  for +labels: CodeLabels.Code<V,CodeOccurrence.MapId<C,family>,CR,MR>
  for +code: ImplCode.Code<C,V,CR,MR,UV,UE,family>
  for +original: TranslateBankCode.Code<C,V,CodeOccurrence.MapId<C,family>,F,S,A,R>
  for +p: S
  for +binding: CodeGraph.Code<A(p),R(p),UV,UE>
  for image: ImplTranslate.Preimage<C,V,CodeOccurrence.MapId<C,family>,F,S,A,R,UV,UE,original,ImplCode.label(C,V,CR,MR,UV,UE,family,code),TranslateFormula.Formula{p,binding}>
  (TranslateBankCode.Member(C,UV,UE,F,S,A,R,ImplDeclarations.bank(C,V,CR,MR,UV,UE,F,S,A,R,family,roles,labels,code,original),p,binding))



law candidate_identity:
  (CodeGraph.Same(SourceFixture.Owner,SourceFixture.Maps(),Bool,LabelFixture.MapRef,Candidate.label(),ImageFixture.label()))

law familynamingfixture_family_valid:
  (WF.WellFormed<SourceFixture.Owner,SourceFixture.family()>)

law familynamingfixture_naming_valid:
  (Naming.Naming<SourceFixture.Owner,SourceFixture.Owner,Bool,LabelFixture.MapRef,SourceFixture.family(),SourceFixture.roles(),LabelFixture.labels()>)

law sourcefixture_endpoints:
  (CodeGraph.ShapeValid(SourceFixture.Owner,SourceFixture.Maps(),SourceFixture.graph()))

law sourcefixture_normalize:
  for +e: SourceFixture.Maps()
  ({SourceFixture.actual(SourceFixture.tag(e)) == e : SourceFixture.Maps()})

law labelfixture_source_factor:
  for +e: SourceFixture.Maps()
  ({LabelFixture.class_ref(SourceFixture.source(e)) == LabelFixture.source_ref(LabelFixture.map_ref(e)) : Bool})

law labelfixture_target_factor:
  for +e: SourceFixture.Maps()
  ({LabelFixture.class_ref(SourceFixture.target(e)) == LabelFixture.target_ref(LabelFixture.map_ref(e)) : Bool})

law labelfixture_incidence:
  (Used.Incidence(SourceFixture.Owner,SourceFixture.Maps(),Bool,LabelFixture.MapRef,SourceFixture.graph(),CodeFn.Code{LabelFixture.class_ref},CodeFn.Code{LabelFixture.map_ref}))

law labelfixture_parents_distinct:
  for same: {LabelFixture.LeftParent{} == LabelFixture.RightParent{} : LabelFixture.MapRef}
  (Empty)

law labelfixture_parent_names:
  (Name.Same(LabelFixture.map_name(SourceFixture.left_parent()),LabelFixture.map_name(SourceFixture.right_parent())))

law imagefixture_classes_valid:
  (CodeImage.Valid<SourceFixture.Owner,Bool,Bool,CodeFn.Code{LabelFixture.class_ref},ImageFixture.classes()>)

law imagefixture_maps_valid:
  (CodeImage.Valid<SourceFixture.Maps(),LabelFixture.MapRef,LabelFixture.MapRef,CodeFn.Code{LabelFixture.map_ref},ImageFixture.maps()>)

law imagefixture_inputs:
  (ImplCode.Inputs(SourceFixture.Owner,SourceFixture.Owner,Bool,LabelFixture.MapRef,Bool,LabelFixture.MapRef,SourceFixture.family(),SourceFixture.roles(),LabelFixture.labels(),ImageFixture.code()))

law imagefixture_label_valid:
  (CodeGraph.Valid(SourceFixture.Owner,SourceFixture.Maps(),Bool,LabelFixture.MapRef,SourceFixture.graph(),ImageFixture.graph(),ImageFixture.label()))

law imagefixture_graph_valid:
  (CodeGraph.ShapeValid(Bool,LabelFixture.MapRef,ImageFixture.graph()))

law imagefixture_source_at:
  for +ref: LabelFixture.MapRef
  (CodeFn.At(LabelFixture.MapRef,Bool,ImageFixture.source_code(ImageFixture.graph()),ref,LabelFixture.source_ref(ref)))

law imagefixture_target_at:
  for +ref: LabelFixture.MapRef
  (CodeFn.At(LabelFixture.MapRef,Bool,ImageFixture.target_code(ImageFixture.graph()),ref,LabelFixture.target_ref(ref)))

law bankfixture_signature:
  (TranslateDiagram.Signature<Unit,BankFixture.vertices,BankFixture.arrows,BankFixture.arity>)

law bankfixture_binding_valid:
  for +e: SourceFixture.Maps()
  (CodeGraph.Valid(BankFixture.Vertex,Bool,SourceFixture.Owner,SourceFixture.Maps(),BankFixture.arity(Unit{}),SourceFixture.graph(),BankFixture.binding(e)))

law bankfixture_formula_valid:
  for +e: SourceFixture.Maps()
  (TranslateFormula.Valid(Unit,BankFixture.vertices,BankFixture.arrows,BankFixture.arity,SourceFixture.Owner,SourceFixture.Maps(),SourceFixture.graph(),BankFixture.formula(e)))

law bankfixture_admission:
  (TranslateBank.Admission(SourceFixture.Owner,SourceFixture.Owner,SourceFixture.Maps(),SourceFixture.Maps(),Unit,BankFixture.vertices,BankFixture.arrows,BankFixture.arity,SourceFixture.graph(),BankFixture.code()))

law bankfixture_key:
  for +i: SourceFixture.Maps()
  for +j: SourceFixture.Maps()
  for symbols: {Unit{} == Unit{} : Unit}
  for bag: Arguments.SameBag(Unit,BankFixture.vertices,BankFixture.arrows,SourceFixture.Owner,SourceFixture.Maps(),BankFixture.formula(i),BankFixture.formula(j))
  ({i == j : SourceFixture.Maps()})

law bankfixture_total:
  (WF2.TotalArgs(SourceFixture.Owner,SourceFixture.Owner,SourceFixture.Maps(),SourceFixture.Maps(),Unit,BankFixture.vertices,BankFixture.arrows,BankFixture.code()))

law bankfixture_valid:
  (WF2.WellFormed<SourceFixture.Owner,SourceFixture.Owner,SourceFixture.Maps(),SourceFixture.Maps(),Unit,BankFixture.vertices,BankFixture.arrows,BankFixture.code()>)

law bankfixture_complete:
  for arg: Box.Box<Bool>
  (Either<&2,&2,{arg == Box.Box{False{}} : Box.Box<Bool>},{arg == Box.Box{True{}} : Box.Box<Bool>}>)

law candidate_valid_at:
  for +keep: Bool
  (CodeGraph.Valid(SourceFixture.Owner,SourceFixture.Maps(),Bool,LabelFixture.MapRef,SourceFixture.graph(),ImageFixture.graph(),Candidate.label_at(keep)))

law candidate_valid:
  (CodeGraph.Valid(SourceFixture.Owner,SourceFixture.Maps(),Bool,LabelFixture.MapRef,SourceFixture.graph(),ImageFixture.graph(),Candidate.label()))

law candidate_original_exact:
  (CodeGraph.Same(SourceFixture.Owner,SourceFixture.Maps(),Bool,LabelFixture.MapRef,Candidate.label_at(True{}),ImageFixture.label()))

law candidate_moved_rejected:
  for same: CodeGraph.Same(SourceFixture.Owner,SourceFixture.Maps(),Bool,LabelFixture.MapRef,Candidate.label_at(False{}),ImageFixture.label())
  (Empty)

law candidate_original_reflection:
  (Candidate.Reflection(True{}))

law candidate_moved_identifies:
  (CodeImage.Same(SourceFixture.Maps(),LabelFixture.MapRef,CodeGraph.edge_code(SourceFixture.Owner,SourceFixture.Maps(),Bool,LabelFixture.MapRef,Candidate.label_at(False{})),SourceFixture.left_parent(),SourceFixture.right_parent()))

law candidate_moved_identity_rejected:
  for reflect: Candidate.Reflection(False{})
  (Empty)

law translationfixture_admission:
  (TranslateBank.Admission(SourceFixture.Owner,Bool,LabelFixture.MapRef,SourceFixture.Maps(),Unit,BankFixture.vertices,BankFixture.arrows,BankFixture.arity,ImageFixture.graph(),TranslationFixture.code()))

law translationfixture_hom:
  (TranslateDiagram.Hom<Unit,BankFixture.vertices,BankFixture.arrows,BankFixture.arity,SourceFixture.Owner,SourceFixture.Maps(),Bool,LabelFixture.MapRef,SourceFixture.graph(),ImageFixture.graph(),TranslateBankCode.Member(SourceFixture.Owner,SourceFixture.Owner,SourceFixture.Maps(),SourceFixture.Maps(),Unit,BankFixture.vertices,BankFixture.arrows,BankFixture.code()),TranslateBankCode.Member(SourceFixture.Owner,Bool,LabelFixture.MapRef,SourceFixture.Maps(),Unit,BankFixture.vertices,BankFixture.arrows,TranslationFixture.code())>)

law translationfixture_declared:
  for +id: SourceFixture.Maps()
  (TranslateDiagram.Declared(Unit,BankFixture.vertices,BankFixture.arrows,BankFixture.arity,Bool,LabelFixture.MapRef,ImageFixture.graph(),TranslateBankCode.Member(SourceFixture.Owner,Bool,LabelFixture.MapRef,SourceFixture.Maps(),Unit,BankFixture.vertices,BankFixture.arrows,TranslationFixture.code()),Unit{},TranslateFormula.binding(Unit,BankFixture.vertices,BankFixture.arrows,Bool,LabelFixture.MapRef,TranslationFixture.formula(id))))

law translationfixture_preimage:
  for +id: SourceFixture.Maps()
  (ImplTranslate.Preimage<SourceFixture.Owner,SourceFixture.Owner,SourceFixture.Maps(),SourceFixture.Maps(),Unit,BankFixture.vertices,BankFixture.arrows,Bool,LabelFixture.MapRef,BankFixture.code(),ImageFixture.label(),TranslationFixture.formula(id)>)

law translationfixture_head_collision:
  (TranslateFormula.Same(Unit,BankFixture.vertices,BankFixture.arrows,Bool,LabelFixture.MapRef,TranslationFixture.formula(SourceFixture.left_head()),TranslationFixture.formula(SourceFixture.right_head())))

law translationfixture_head_bags:
  (Arguments.SameBag(Unit,BankFixture.vertices,BankFixture.arrows,Bool,LabelFixture.MapRef,TranslationFixture.formula(SourceFixture.left_head()),TranslationFixture.formula(SourceFixture.right_head())))

law translationfixture_heads_distinct:
  for same: {SourceFixture.left_head() == SourceFixture.right_head() : SourceFixture.Maps()}
  (Empty)

law translationfixture_translated_key_rejected:
  for key: WF2.LiteralKey(SourceFixture.Owner,Bool,LabelFixture.MapRef,SourceFixture.Maps(),Unit,BankFixture.vertices,BankFixture.arrows,TranslationFixture.code())
  (Empty)

law translationfixture_candidate_admission:
  (TranslateBank.Admission(SourceFixture.Owner,Bool,LabelFixture.MapRef,SourceFixture.Maps(),Unit,BankFixture.vertices,BankFixture.arrows,BankFixture.arity,ImageFixture.graph(),TranslationFixture.candidate_code()))

law translationfixture_image_member:
  for +id: SourceFixture.Maps()
  (TranslateBankCode.Member(SourceFixture.Owner,Bool,LabelFixture.MapRef,SourceFixture.Maps(),Unit,BankFixture.vertices,BankFixture.arrows,TranslationFixture.code(),Unit{},TranslateFormula.binding(Unit,BankFixture.vertices,BankFixture.arrows,Bool,LabelFixture.MapRef,TranslationFixture.formula(id))))

law fixture_model:
  (Bundle.Model<SourceFixture.Owner,SourceFixture.Owner,SourceFixture.Maps(),Bool,LabelFixture.MapRef,Unit,BankFixture.vertices,BankFixture.arrows,BankFixture.arity>)

law fixture_class_merge:
  (CodeImage.Same(SourceFixture.Owner,Bool,CodeImage.label(SourceFixture.Owner,Bool,Bool,ImageFixture.classes()),SourceFixture.Left{},SourceFixture.Right{}))

law fixture_classes_distinct:
  for same: {SourceFixture.Left{} == SourceFixture.Right{} : SourceFixture.Owner}
  (Empty)

law fixture_head_merge:
  (ImplEndpoints.FullSame(Bool,SourceFixture.Maps(),LabelFixture.MapRef,ImageFixture.graph(),CodeImage.label(SourceFixture.Maps(),LabelFixture.MapRef,LabelFixture.MapRef,ImageFixture.maps()),SourceFixture.left_head(),SourceFixture.right_head()))

law fixture_parallel_sources:
  (CodeImage.Same(LabelFixture.MapRef,Bool,ImageFixture.source_code(ImageFixture.graph()),LabelFixture.LeftParent{},LabelFixture.RightParent{}))

law fixture_parallel_targets:
  (CodeImage.Same(LabelFixture.MapRef,Bool,ImageFixture.target_code(ImageFixture.graph()),LabelFixture.LeftParent{},LabelFixture.RightParent{}))

law fixture_parallel_distinct:
  for equal: ImplEndpoints.FullSame(Bool,SourceFixture.Maps(),LabelFixture.MapRef,ImageFixture.graph(),CodeImage.label(SourceFixture.Maps(),LabelFixture.MapRef,LabelFixture.MapRef,ImageFixture.maps()),SourceFixture.left_parent(),SourceFixture.right_parent())
  (Empty)

law fixture_source_conflict:
  for incidence: Fixture.Conflict()
  (Empty)

law fixture_target_conflict:
  for incidence: Fixture.Conflict()
  (Empty)

law fixture_repeated_occurrences:
  for same: {False{} == True{} : Bool}
  (Empty)

law fixture_repeated_images:
  ({TranslationFixture.edge(SourceFixture.right_head(),False{}) == TranslationFixture.edge(SourceFixture.right_head(),True{}) : LabelFixture.MapRef})

law fixture_isolated_retained:
  ({TranslationFixture.isolated(SourceFixture.right_head()) == Fixture.class_value(SourceFixture.Right{}) : Bool})

law observations:
  ({Comparison.main() == [1n,1n,1n,0n,0n,1n,2n,2n,1n,1n,0n,0n,1n,2n] : List<&2,Nat>})
