import Base
import ./Binding.bend as CompileBinding
import ./Compile.bend as Compile
import ./Source.bend as Source
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ./Comparison.bend as Comparison
import ../compile_structure/Lookup.bend as Lookup
import ../compile_structure/Input.bend as CompileInput
import ../compile_structure/Family.bend as CompileFamily
import ../syntax/Context.bend as Context
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../shape/Recipe.bend as Recipe
import ../shape_diagram/Declarations.bend as ShapeDeclarations
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as FamOcc
import ../mcs_family/Roles.bend as Roles
import ../mcs_formulas/Code.bend as BankCode
import ../mcs_formulas/Bank.bend as Bank
import ../mcs_formulas/WellFormed.bend as FormulasWF
import ../mcs_formulas/LocalBinding.bend as LocalBinding
import ../mcs_formulas/Bundle.bend as Bundle
import ../constraint_support/Support.bend as Support
import ../../FormalCD/structure/Arrow.bend as Arrow
import ../../FormalCD/vocabulary/Builtins.bend as Builtins
import ../../FormalCD/vocabulary/Code.bend as Vocabulary
import ../../FormalCD/vocabulary/Embed.bend as Embed
import ../../FormalCD/vocabulary/Extension.bend as Extension
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# SoSyM §6.2.2–§6.2.4, Figure 23 and Tables 5–8: complete constraint support
# bindings, disjoint vocabulary extension, combined local + constraint formula
# bank, and total structural Compile producing a certified MCS Model.

# [proof->req~clafer-compile-formulas~1]
law binding_vertices:
  for +ast: Traversal.AST
  for +attachments: CompileInput.Attachments(ast)
  for +q: CompileInput.ConstraintId<ast>
  for +v: Support.Vertex(CompileBinding.support_at(ast,attachments,q))
  ({Lookup.source_id(ast,CompileBinding.vertex(ast,attachments,q,v)) ==
    Support.class_id(CompileBinding.support_at(ast,attachments,q),v) : Context.DeclId})

# [proof->req~clafer-compile-formulas~1]
law binding_maps:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  for +q: CompileInput.ConstraintId<ast>
  for +e: Support.Edge(CompileBinding.support_at(ast,attachments,q))
  (Fn.At(Support.Edge(CompileBinding.support_at(ast,attachments,q)),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Graph.edge_code(Support.Vertex(CompileBinding.support_at(ast,attachments,q)),
      Support.Edge(CompileBinding.support_at(ast,attachments,q)),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompileBinding.binding_code(ast,root_fallback,hnodup,attachments,q)),
    e,CompileBinding.bound_arrow(ast,root_fallback,hnodup,attachments,q,e)))

# [proof->req~clafer-compile-formulas~1]
law binding_context:
  for +ast: Traversal.AST
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  for +q: CompileInput.ConstraintId<ast>
  for ctx_resolved: {Context.constraint_context(CompileInput.boundary(ast,q)) ==
                     Lookup.source_id(ast,CompileInput.constraint_owner(ast,q)) : Context.DeclId}
  ({CompileBinding.vertex(ast,attachments,q,Support.context(CompileBinding.support_at(ast,attachments,q))) ==
    CompileInput.constraint_owner(ast,q) : Occurrence.At(ast)})

# [proof->req~clafer-compile-formulas~1]
law binding_valid:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  for +q: CompileInput.ConstraintId<ast>
  (Graph.Valid(Support.Vertex(CompileBinding.support_at(ast,attachments,q)),
    Support.Edge(CompileBinding.support_at(ast,attachments,q)),
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Support.shape(CompileBinding.support_at(ast,attachments,q)),
    Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
      CompileFamily.family_code(ast,root_fallback),
      CompileFamily.roles_code(ast,root_fallback)),
    CompileBinding.binding_code(ast,root_fallback,hnodup,attachments,q)))

# [proof->req~formalcd-signature-extension~1]
law vocabulary_valid:
  for +ast: Traversal.AST
  for +attachments: CompileInput.Attachments(ast)
  (Vocabulary.Valid<Compile.Symbols(ast),
    Compile.VocabVertices(ast,attachments),
    Compile.VocabEdges(ast,attachments),
    Compile.vocab_arity(ast,attachments),
    Extension.include(CompileInput.ConstraintId<ast>),
    Compile.vocabulary_code(ast,attachments)>)

# [proof->req~formalcd-signature-extension~1]
law vocabulary_signature:
  for +ast: Traversal.AST
  for +attachments: CompileInput.Attachments(ast)
  (Diagram.Signature<Compile.Symbols(ast),
    Compile.VocabVertices(ast,attachments),
    Compile.VocabEdges(ast,attachments),
    Compile.vocab_arity(ast,attachments)>)

# [proof->req~clafer-compile-formulas~1]
# [proof->req~clafer-mcs-formulas~1]
law formulas_admitted:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  (Bank.Admission(Occurrence.At(ast),Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Compile.FormulaId(ast,root_fallback),
    Compile.Symbols(ast),
    Compile.VocabVertices(ast,attachments),
    Compile.VocabEdges(ast,attachments),
    Compile.vocab_arity(ast,attachments),
    Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
      CompileFamily.family_code(ast,root_fallback),
      CompileFamily.roles_code(ast,root_fallback)),
    Compile.formulas_code(ast,root_fallback,hnodup,attachments)))

# [proof->req~clafer-compile-formulas~1]
# [proof->req~clafer-mcs-formulas~1]
law formulas_well_formed:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  (FormulasWF.WellFormed<Occurrence.At(ast),Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Compile.FormulaId(ast,root_fallback),
    Compile.Symbols(ast),
    Compile.VocabVertices(ast,attachments),
    Compile.VocabEdges(ast,attachments),
    Compile.formulas_code(ast,root_fallback,hnodup,attachments)>)

# [proof->req~clafer-compile-contract~1]
# [proof->req~clafer-compile-structure~1]
law compile_well_formed:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for input: CompileInput.Input<ast>
  (&att: CompileInput.Attachments(ast) ->
    &code: Bundle.Code<Occurrence.At(ast),Occurrence.At(ast),
      Compile.FormulaId(ast,root_fallback),
      Context.DeclId,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Compile.Symbols(ast),
      Compile.VocabVertices(ast,att),
      Compile.VocabEdges(ast,att)> ->
      Bundle.Valid(Occurrence.At(ast),Occurrence.At(ast),
        Compile.FormulaId(ast,root_fallback),
        Context.DeclId,
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Compile.Symbols(ast),
        Compile.VocabVertices(ast,att),
        Compile.VocabEdges(ast,att),
        code))

# [proof->req~clafer-compile-formulas~1]
law shape_declared:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  for +c: Occurrence.At(ast)
  for +p: Builtin.Symbol
  for +b_loc: Graph.Code<Arity.vertices(p),Arity.edges(p),
    Recipe.Classes(Family.shape(Occurrence.At(ast),CompileFamily.row_at(ast,c))),
    Recipe.Maps(Family.shape(Occurrence.At(ast),CompileFamily.row_at(ast,c)))>
  for member: ShapeDeclarations.Entry<Family.shape(Occurrence.At(ast),CompileFamily.row_at(ast,c)),
    Formula.Formula{p,b_loc}>
  (BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Compile.FormulaId(ast,root_fallback),
    Compile.Symbols(ast),
    Compile.VocabVertices(ast,attachments),
    Compile.VocabEdges(ast,attachments),
    Compile.formulas_code(ast,root_fallback,hnodup,attachments),
    Inl{p},
    Embed.binding(Compile.Symbols(ast),
      Compile.VocabVertices(ast,attachments),
      Compile.VocabEdges(ast,attachments),
      Extension.include(CompileInput.ConstraintId<ast>),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Compile.vocabulary_code(ast,attachments),p,
      Graph.compose(Arity.vertices(p),Arity.edges(p),
        Recipe.Classes(Family.shape(Occurrence.At(ast),CompileFamily.row_at(ast,c))),
        Recipe.Maps(Family.shape(Occurrence.At(ast),CompileFamily.row_at(ast,c))),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        b_loc,
        LocalBinding.binding(Occurrence.At(ast),Occurrence.At(ast),
          CompileFamily.family_code(ast,root_fallback),
          CompileFamily.roles_code(ast,root_fallback),
          c,CompileFamily.row_at(ast,c),{==})))))

# [proof->req~clafer-compile-formulas~1]
law inclusion_declared:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  for +c: Occurrence.At(ast)
  for +slot: FamOcc.At(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c)
  (BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Compile.FormulaId(ast,root_fallback),
    Compile.Symbols(ast),
    Compile.VocabVertices(ast,attachments),
    Compile.VocabEdges(ast,attachments),
    Compile.formulas_code(ast,root_fallback,hnodup,attachments),
    Inl{Builtin.Inclusion{}},
    Embed.binding(Compile.Symbols(ast),
      Compile.VocabVertices(ast,attachments),
      Compile.VocabEdges(ast,attachments),
      Extension.include(CompileInput.ConstraintId<ast>),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Compile.vocabulary_code(ast,attachments),Builtin.Inclusion{},
      Arrow.inclusion(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Builtins.code(),
        Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
          CompileFamily.family_code(ast,root_fallback),
          CompileFamily.roles_code(ast,root_fallback)),
        FamOcc.Inclusion{c,slot}))))

# [proof->req~clafer-compile-formulas~1]
law constraint_declared:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  for +q: CompileInput.ConstraintId<ast>
  (BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Compile.FormulaId(ast,root_fallback),
    Compile.Symbols(ast),
    Compile.VocabVertices(ast,attachments),
    Compile.VocabEdges(ast,attachments),
    Compile.formulas_code(ast,root_fallback,hnodup,attachments),
    Inr{q},
    CompileBinding.binding_code(ast,root_fallback,hnodup,attachments,q)))

# [proof->req~clafer-compile-formulas~1]
law fixture_repeated_support_maps:
  (({Source.e1() == Source.e6() : Index.At(7n)} -> Empty) &
   {CompileBinding.bound_arrow(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Source.q0(),Source.e1()) ==
    CompileBinding.bound_arrow(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Source.q0(),Source.e6()) :
    FamOcc.MapId<Occurrence.At(Source.ast()),CompileFamily.family_code(Source.ast(),Source.c0())>})

# [proof->req~clafer-compile-formulas~1]
law fixture_repeated_support_vertices:
  (({Source.v3() == Source.v4() : Index.At(5n)} -> Empty) &
   {CompileBinding.vertex(Source.ast(),Source.attachments(),Source.q0(),Source.v3()) ==
    CompileBinding.vertex(Source.ast(),Source.attachments(),Source.q0(),Source.v4()) :
    Occurrence.At(Source.ast())})

# [proof->req~clafer-compile-formulas~1]
law fixture_repeated_constraint_boundaries:
  ({CompileInput.boundary(Source.ast(),Source.q0()) ==
    CompileInput.boundary(Source.ast(),Source.q1()) : Context.Constraint} &
   (({Source.q0() == Source.q1() : CompileInput.ConstraintId<Source.ast()>} -> Empty) &
    ({Formula.symbol(Compile.Symbols(Source.ast()),
        Compile.VocabVertices(Source.ast(),Source.attachments()),
        Compile.VocabEdges(Source.ast(),Source.attachments()),
        Occurrence.At(Source.ast()),
        FamOcc.MapId<Occurrence.At(Source.ast()),CompileFamily.family_code(Source.ast(),Source.c0())>,
        Compile.formula_at(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Inr{Source.q0()})) ==
      Formula.symbol(Compile.Symbols(Source.ast()),
        Compile.VocabVertices(Source.ast(),Source.attachments()),
        Compile.VocabEdges(Source.ast(),Source.attachments()),
        Occurrence.At(Source.ast()),
        FamOcc.MapId<Occurrence.At(Source.ast()),CompileFamily.family_code(Source.ast(),Source.c0())>,
        Compile.formula_at(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Inr{Source.q1()})) :
      Compile.Symbols(Source.ast())} -> Empty)))

# [proof->req~clafer-compile-formulas~1]
law fixture_isolated_vertex_retained:
  ((@+e: Index.At(7n) ->
     (({Support.map_source(CompileBinding.support_at(Source.ast(),Source.attachments(),Source.q0()),e) == Source.v4() : Index.At(5n)} -> Empty) &
      ({Support.map_target(CompileBinding.support_at(Source.ast(),Source.attachments(),Source.q0()),e) == Source.v4() : Index.At(5n)} -> Empty))) &
   {CompileBinding.vertex(Source.ast(),Source.attachments(),Source.q0(),Source.v4()) == Source.basic() :
    Occurrence.At(Source.ast())})

# [proof->req~clafer-compile-formulas~1]
law candidate_original_exact:
  ({Candidate.candidate_vertex(Source.v4()) == Source.basic() : Occurrence.At(Source.ast())})

# [proof->req~clafer-compile-formulas~1]
law candidate_binding_valid:
  for +keep: Bool
  (Graph.Valid(Index.At(5n),Index.At(7n),
    Occurrence.At(Source.ast()),
    FamOcc.MapId<Occurrence.At(Source.ast()),CompileFamily.family_code(Source.ast(),Source.c0())>,
    Support.shape(CompileBinding.support_at(Source.ast(),Source.attachments(),Source.q0())),
    Roles.graph(Occurrence.At(Source.ast()),Occurrence.At(Source.ast()),
      CompileFamily.family_code(Source.ast(),Source.c0()),
      CompileFamily.roles_code(Source.ast(),Source.c0())),
    Candidate.candidate_binding_at(keep)))

# [proof->req~clafer-compile-formulas~1]
law candidate_mutated_rejected:
  for bad: {Lookup.source_id(Source.ast(),Candidate.candidate_vertex_at(False{},Source.v4())) ==
            Support.class_id(CompileBinding.support_at(Source.ast(),Source.attachments(),Source.q0()),Source.v4()) :
            Context.DeclId}
  (Empty)

# [proof->req~clafer-mcs-formulas~1]
# [proof->req~formalcd-signature-extension~1]
law observations:
  ({Comparison.main() == [1n,1n,1n,1n,1n,1n,1n,1n,0n,0n,2n] : List<&2,Nat>})
