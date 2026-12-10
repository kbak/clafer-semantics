import Base
import ./Binding.bend as CompileBinding
import ../compile_structure/Lookup.bend as Lookup
import ../compile_structure/Input.bend as CompileInput
import ../compile_structure/Family.bend as CompileFamily
import ../compile_structure/Labels.bend as CompileLabels
import ../compile_local/Id.bend as LocalId
import ../compile_local/Bank.bend as LocalBank
import ../compile_local/Key.bend as LocalKey
import ../compile_local/Inventory.bend as LocalInventory
import ../syntax/Context.bend as Context
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../shape/Recipe.bend as Recipe
import ../shape_diagram/Declarations.bend as ShapeDeclarations
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as FamOcc
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/Canonical.bend as Canonical
import ../mcs_labels/Code.bend as Labels
import ../mcs_formulas/Arguments.bend as Arguments
import ../mcs_formulas/Bag.bend as Bag
import ../mcs_formulas/Code.bend as BankCode
import ../mcs_formulas/Bank.bend as Bank
import ../mcs_formulas/WellFormed.bend as FormulasWF
import ../mcs_formulas/LocalBinding.bend as LocalBinding
import ../mcs_formulas/Bundle.bend as Bundle
import ../constraint_support/Support.bend as Support
import ../constraint_typing/Constraint.bend as ConstraintTyping
import ../../FormalCD/structure/Arrow.bend as Arrow
import ../../FormalCD/vocabulary/Builtins.bend as Builtins
import ../../FormalCD/vocabulary/Code.bend as Vocabulary
import ../../FormalCD/vocabulary/Embed.bend as Embed
import ../../FormalCD/vocabulary/Extension.bend as Extension
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/ambient/Vertex.bend as Box
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# SoSyM §6.2.4, Figure 23 and Tables 5–8: disjoint vocabulary extension,
# combined local + occurrence-indexed constraint formula bank, and total
# structural Compile producing a certified MCS Model.

# Disjoint vocabulary extension over ConstraintId<ast>.
def extra_vertices(+ast: Traversal.AST, +attachments: CompileInput.Attachments(ast),
    q: CompileInput.ConstraintId<ast>) -> Data:
  Support.Vertex(CompileBinding.support_at(ast,attachments,q))

def extra_edges(+ast: Traversal.AST, +attachments: CompileInput.Attachments(ast),
    q: CompileInput.ConstraintId<ast>) -> Data:
  Support.Edge(CompileBinding.support_at(ast,attachments,q))

def extra_code(+ast: Traversal.AST, +attachments: CompileInput.Attachments(ast)) ->
    Extension.Extra<CompileInput.ConstraintId<ast>,
      extra_vertices(ast,attachments),
      extra_edges(ast,attachments)>:
  Extension.Extra{
    q => e => Support.map_source(CompileBinding.support_at(ast,attachments,q),e),
    q => e => Support.map_target(CompileBinding.support_at(ast,attachments,q),e)
  }

def Symbols(+ast: Traversal.AST) -> Data:
  Extension.Symbols(CompileInput.ConstraintId<ast>)

def VocabVertices(+ast: Traversal.AST, +attachments: CompileInput.Attachments(ast)) ->
    @p: Symbols(ast) -> Data:
  Extension.vertices(CompileInput.ConstraintId<ast>,extra_vertices(ast,attachments))

def VocabEdges(+ast: Traversal.AST, +attachments: CompileInput.Attachments(ast)) ->
    @p: Symbols(ast) -> Data:
  Extension.edges(CompileInput.ConstraintId<ast>,extra_edges(ast,attachments))

def vocab_arity(+ast: Traversal.AST, +attachments: CompileInput.Attachments(ast)) ->
    @p: Symbols(ast) ->
      Graph.Shape<VocabVertices(ast,attachments)(p),VocabEdges(ast,attachments)(p)>:
  Extension.shape(CompileInput.ConstraintId<ast>,
    extra_vertices(ast,attachments),
    extra_edges(ast,attachments),
    extra_code(ast,attachments))

# [impl->req~formalcd-signature-extension~1]
# [impl->req~clafer-compile-formulas~1]
def vocabulary_code(+ast: Traversal.AST, +attachments: CompileInput.Attachments(ast)) ->
    Vocabulary.Code<Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),
      Extension.include(CompileInput.ConstraintId<ast>)>:
  Extension.code(CompileInput.ConstraintId<ast>,
    extra_vertices(ast,attachments),
    extra_edges(ast,attachments))

# [proof->req~formalcd-signature-extension~1]
def vocabulary_valid(+ast: Traversal.AST, +attachments: CompileInput.Attachments(ast)) ->
    Vocabulary.Valid<Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),
      vocab_arity(ast,attachments),
      Extension.include(CompileInput.ConstraintId<ast>),
      vocabulary_code(ast,attachments)>:
  Extension.valid(CompileInput.ConstraintId<ast>,
    extra_vertices(ast,attachments),
    extra_edges(ast,attachments),
    extra_code(ast,attachments))

# [proof->req~formalcd-signature-extension~1]
def vocabulary_signature(+ast: Traversal.AST, +attachments: CompileInput.Attachments(ast)) ->
    Diagram.Signature<Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),
      vocab_arity(ast,attachments)>:
  Extension.signature(CompileInput.ConstraintId<ast>,
    extra_vertices(ast,attachments),
    extra_edges(ast,attachments),
    extra_code(ast,attachments),
    Diagram.Signature{q => (Support.shape(CompileBinding.support_at(ast,attachments,q)),
      ({==},Support.shape_valid(CompileBinding.support_at(ast,attachments,q))))})

# Combined local + constraint formula bank.
def FormulaId(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast)) -> Data:
  Either<&2,&2,
    LocalId.LocalId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    CompileInput.ConstraintId<ast>>

def formula_owner(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    fid: FormulaId(ast,root_fallback)) -> Occurrence.At(ast):
  match fid:
    case Inl{l}: LocalId.owner(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),l)
    case Inr{q}: CompileInput.constraint_owner(ast,q)

def embed_builtin_formula(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast),
    +f: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>) ->
    Formula.Code<Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>:
  match f:
    case Formula.Formula{p,b}:
      Formula.Formula{
        Inl{p},
        Embed.binding(Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),
          Extension.include(CompileInput.ConstraintId<ast>),
          Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          vocabulary_code(ast,attachments),p,b)
      }

# [impl->req~clafer-compile-formulas~1]
def formula_at(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +fid: FormulaId(ast,root_fallback)) ->
    Formula.Code<Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>:
  match fid:
    case Inl{l}:
      embed_builtin_formula(ast,root_fallback,attachments,
        LocalBank.formula_at(Occurrence.At(ast),
          CompileFamily.root_at(ast,root_fallback),
          c => CompileFamily.row_at(ast,c),
          l))
    case Inr{q}:
      Formula.Formula{
        Inr{q},
        CompileBinding.binding_code(ast,root_fallback,hnodup,attachments,q)
      }

# [impl->req~clafer-compile-formulas~1]
def formulas_code(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast)) ->
    BankCode.Code<Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      FormulaId(ast,root_fallback),
      Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments)>:
  BankCode.Code{
    Fn.Code{fid => formula_owner(ast,root_fallback,fid)},
    fid => formula_at(ast,root_fallback,hnodup,attachments,fid)
  }

def role_endpoints(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast)) ->
    Roles.Endpoints(Occurrence.At(ast),Occurrence.At(ast),
      CompileFamily.family_code(ast,root_fallback),
      CompileFamily.roles_code(ast,root_fallback)):
  Canonical.endpoints(Occurrence.At(ast),
    CompileFamily.family_code(ast,root_fallback),
    CompileFamily.family_live(ast,root_fallback),
    CompileFamily.family_live(ast,root_fallback),
    CompileFamily.family_live(ast,root_fallback),
    CompileFamily.family_live(ast,root_fallback))

def embed_builtin_valid(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast),
    +f: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
    fv: Formula.Valid(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,root_fallback),
        CompileFamily.roles_code(ast,root_fallback)),
      f)) ->
    Formula.Valid(Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),
      vocab_arity(ast,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,root_fallback),
        CompileFamily.roles_code(ast,root_fallback)),
      embed_builtin_formula(ast,root_fallback,attachments,f)):
  match f:
    case Formula.Formula{p,b}:
      +p: Builtin.Symbol = p
      +b: Graph.Code<Arity.vertices(p),Arity.edges(p),Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>> = b
      Embed.valid_at(Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),
        vocab_arity(ast,attachments),
        Extension.include(CompileInput.ConstraintId<ast>),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
          CompileFamily.family_code(ast,root_fallback),
          CompileFamily.roles_code(ast,root_fallback)),
        vocabulary_code(ast,attachments),p,b,
        Extension.at(CompileInput.ConstraintId<ast>,
          extra_vertices(ast,attachments),
          extra_edges(ast,attachments),
          extra_code(ast,attachments),p),
        fv)

def admit_local_in_bank(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +l: LocalId.LocalId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    loc_at: Bank.At(Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      LocalId.LocalId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,root_fallback),
        CompileFamily.roles_code(ast,root_fallback)),
      LocalBank.code(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)),
      l)) ->
    Bank.At(Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      FormulaId(ast,root_fallback),
      Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),
      vocab_arity(ast,attachments),
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,root_fallback),
        CompileFamily.roles_code(ast,root_fallback)),
      formulas_code(ast,root_fallback,hnodup,attachments),
      Inl{l}):
  match loc_at:
    case (f_loc,(h_eq,fv)):
      +f_loc: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>> = f_loc
      (embed_builtin_formula(ast,root_fallback,attachments,f_loc),
       (Equal.cong(
          Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
          Formula.Code<Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
          x => embed_builtin_formula(ast,root_fallback,attachments,x),
          f_loc,
          LocalBank.formula_at(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),c => CompileFamily.row_at(ast,c),l),
          h_eq),
        embed_builtin_valid(ast,root_fallback,attachments,f_loc,fv)))

def formulas_admitted_at(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +fid: FormulaId(ast,root_fallback)) ->
    Bank.At(Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      FormulaId(ast,root_fallback),
      Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),
      vocab_arity(ast,attachments),
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,root_fallback),
        CompileFamily.roles_code(ast,root_fallback)),
      formulas_code(ast,root_fallback,hnodup,attachments),
      fid):
  match fid:
    case Inl{l}:
      admit_local_in_bank(ast,root_fallback,hnodup,attachments,l,
        LocalBank.admit_at(Occurrence.At(ast),
          CompileFamily.root_at(ast,root_fallback),
          c => CompileFamily.row_at(ast,c),
          l,
          CompileFamily.family_live(ast,root_fallback),
          role_endpoints(ast,root_fallback)))
    case Inr{q}:
      +q: CompileInput.ConstraintId<ast> = q
      (Formula.Formula{Inr{q},CompileBinding.binding_code(ast,root_fallback,hnodup,attachments,q)},
       ({==},CompileBinding.binding_valid(ast,root_fallback,hnodup,attachments,q)))

def formulas_admitted(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast)) ->
    Bank.Admission(Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      FormulaId(ast,root_fallback),
      Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),
      vocab_arity(ast,attachments),
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,root_fallback),
        CompileFamily.roles_code(ast,root_fallback)),
      formulas_code(ast,root_fallback,hnodup,attachments)):
  fid => formulas_admitted_at(ast,root_fallback,hnodup,attachments,fid)

# Formulas.WellFormed: TotalArgs and LiteralKey.
def first_edge(+n: Nat, pos: Order.LE(1n,n)) -> Index.At(n):
  match n:
    case 0n: Index.absurd(Empty,pos)
    case 1n+p: Index.ZeroIndex{}

def local_arg_embedded(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast),
    +l: LocalId.LocalId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>) ->
    Arguments.Args(Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      embed_builtin_formula(ast,root_fallback,attachments,
        LocalBank.formula_at(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),
          c => CompileFamily.row_at(ast,c),l))):
  match l:
    case LocalId.SetValued{c,map,ordinary}: Box.Box{Unit{}}
    case LocalId.Multiplicity{c,map}: Box.Box{Unit{}}
    case LocalId.Inclusion{c,slot}: Box.Box{Unit{}}
    case LocalId.Inverse{c,parent}: Box.Box{False{}}
    case LocalId.Commutation{c,parent,reference}: Box.Box{Arity.FirstArrow{}}
    case LocalId.LiteralKey{c,set,parent}: Box.Box{Index.ZeroIndex{}}

def formulas_total_args_at(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +fid: FormulaId(ast,root_fallback)) ->
    Arguments.Args(Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      formula_at(ast,root_fallback,hnodup,attachments,fid)):
  match fid:
    case Inl{l}: local_arg_embedded(ast,root_fallback,attachments,l)
    case Inr{q}:
      Box.Box{first_edge(Support.map_count(CompileBinding.support_at(ast,attachments,q)),
        CompileInput.positive_support_at(ast,attachments,q))}

def formulas_total_args(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast)) ->
    FormulasWF.TotalArgs(Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      FormulaId(ast,root_fallback),
      Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),
      formulas_code(ast,root_fallback,hnodup,attachments)):
  fid => formulas_total_args_at(ast,root_fallback,hnodup,attachments,fid)

def is_inl_sym(-A: Data, -B: Data, x: Either<&2,&2,A,B>) -> Bool:
  match x:
    case Inl{a}: True{}
    case Inr{b}: False{}

def inl_inr_absurd(-A: Data, -B: Data, -R: Type, -a: A, -b: B,
    eq: {Inl{a} == Inr{b} : Either<&2,&2,A,B>}) -> R:
  Index.absurd(R,CompileLabels.true_false(Equal.cong(Either<&2,&2,A,B>,Bool,is_inl_sym(A,B),Inl{a},Inr{b},eq)))

def inr_inl_absurd(-A: Data, -B: Data, -R: Type, -a: A, -b: B,
    eq: {Inr{b} == Inl{a} : Either<&2,&2,A,B>}) -> R:
  inl_inr_absurd(A,B,R,a,b,Equal.sym(Either<&2,&2,A,B>,Inr{b},Inl{a},eq))

def proj_inl(-A: Data, -B: Data, fallback: A, x: Either<&2,&2,A,B>) -> A:
  match x:
    case Inl{a}: a
    case Inr{b}: fallback

def inl_inj(-A: Data, -B: Data, +a1: A, +a2: A,
    eq: {Inl{a1} == Inl{a2} : Either<&2,&2,A,B>}) -> {a1 == a2 : A}:
  Equal.cong(Either<&2,&2,A,B>,A,proj_inl(A,B,a1),Inl{a1},Inl{a2},eq)

def proj_inr(-A: Data, -B: Data, fallback: B, x: Either<&2,&2,A,B>) -> B:
  match x:
    case Inl{a}: fallback
    case Inr{b}: b

def inr_inj(-A: Data, -B: Data, +b1: B, +b2: B,
    eq: {Inr{b1} == Inr{b2} : Either<&2,&2,A,B>}) -> {b1 == b2 : B}:
  Equal.cong(Either<&2,&2,A,B>,B,proj_inr(A,B,b1),Inr{b1},Inr{b2},eq)

def embedded_symbol_eq(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast),
    +f: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>) ->
    {Formula.symbol(Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),
       Occurrence.At(ast),
       FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
       embed_builtin_formula(ast,root_fallback,attachments,f)) ==
     Inl{Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,
       Occurrence.At(ast),
       FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,f)} :
     Symbols(ast)}:
  match f:
    case Formula.Formula{p,b}: {==}

def unembed_local_bag(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast),
    +l1: LocalId.LocalId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    +l2: LocalId.LocalId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    hb: Arguments.SameBag(Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      embed_builtin_formula(ast,root_fallback,attachments,
        LocalBank.formula_at(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),
          c => CompileFamily.row_at(ast,c),l1)),
      embed_builtin_formula(ast,root_fallback,attachments,
        LocalBank.formula_at(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),
          c => CompileFamily.row_at(ast,c),l2)))) ->
    Arguments.SameBag(Builtin.Symbol,Arity.vertices,Arity.edges,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      LocalBank.formula_at(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),
        c => CompileFamily.row_at(ast,c),l1),
      LocalBank.formula_at(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),
        c => CompileFamily.row_at(ast,c),l2)):
  match l1:
    case LocalId.SetValued{c1,m1,o1}:
      match l2:
        case LocalId.SetValued{c2,m2,o2}: hb
        case LocalId.Multiplicity{c2,m2}: hb
        case LocalId.Inclusion{c2,s2}: hb
        case LocalId.Inverse{c2,p2}: hb
        case LocalId.Commutation{c2,p2,r2}: hb
        case LocalId.LiteralKey{c2,s2,p2}: hb
    case LocalId.Multiplicity{c1,m1}:
      match l2:
        case LocalId.SetValued{c2,m2,o2}: hb
        case LocalId.Multiplicity{c2,m2}: hb
        case LocalId.Inclusion{c2,s2}: hb
        case LocalId.Inverse{c2,p2}: hb
        case LocalId.Commutation{c2,p2,r2}: hb
        case LocalId.LiteralKey{c2,s2,p2}: hb
    case LocalId.Inclusion{c1,s1}:
      match l2:
        case LocalId.SetValued{c2,m2,o2}: hb
        case LocalId.Multiplicity{c2,m2}: hb
        case LocalId.Inclusion{c2,s2}: hb
        case LocalId.Inverse{c2,p2}: hb
        case LocalId.Commutation{c2,p2,r2}: hb
        case LocalId.LiteralKey{c2,s2,p2}: hb
    case LocalId.Inverse{c1,p1}:
      match l2:
        case LocalId.SetValued{c2,m2,o2}: hb
        case LocalId.Multiplicity{c2,m2}: hb
        case LocalId.Inclusion{c2,s2}: hb
        case LocalId.Inverse{c2,p2}: hb
        case LocalId.Commutation{c2,p2,r2}: hb
        case LocalId.LiteralKey{c2,s2,p2}: hb
    case LocalId.Commutation{c1,p1,r1}:
      match l2:
        case LocalId.SetValued{c2,m2,o2}: hb
        case LocalId.Multiplicity{c2,m2}: hb
        case LocalId.Inclusion{c2,s2}: hb
        case LocalId.Inverse{c2,p2}: hb
        case LocalId.Commutation{c2,p2,r2}: hb
        case LocalId.LiteralKey{c2,s2,p2}: hb
    case LocalId.LiteralKey{c1,s1,p1}:
      match l2:
        case LocalId.SetValued{c2,m2,o2}: hb
        case LocalId.Multiplicity{c2,m2}: hb
        case LocalId.Inclusion{c2,s2}: hb
        case LocalId.Inverse{c2,p2}: hb
        case LocalId.Commutation{c2,p2,r2}: hb
        case LocalId.LiteralKey{c2,s2,p2}: hb

def formulas_literal_key_at(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +i: FormulaId(ast,root_fallback),
    +j: FormulaId(ast,root_fallback),
    hs: {Formula.symbol(Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),
           Occurrence.At(ast),
           FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
           formula_at(ast,root_fallback,hnodup,attachments,i)) ==
         Formula.symbol(Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),
           Occurrence.At(ast),
           FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
           formula_at(ast,root_fallback,hnodup,attachments,j)) : Symbols(ast)},
    hb: Arguments.SameBag(Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      formula_at(ast,root_fallback,hnodup,attachments,i),
      formula_at(ast,root_fallback,hnodup,attachments,j))) ->
    {i == j : FormulaId(ast,root_fallback)}:
  match i:
    case Inl{l1}:
      match j:
        case Inl{l2}:
          +l1: LocalId.LocalId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)> = l1
          +l2: LocalId.LocalId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)> = l2
          +f1: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>> =
            LocalBank.formula_at(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),c => CompileFamily.row_at(ast,c),l1)
          +f2: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>> =
            LocalBank.formula_at(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),c => CompileFamily.row_at(ast,c),l2)
          +hs1: {Formula.symbol(Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,embed_builtin_formula(ast,root_fallback,attachments,f1)) ==
            Inl{Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,f1)} : Symbols(ast)} =
            embedded_symbol_eq(ast,root_fallback,attachments,f1)
          +hs2: {Formula.symbol(Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,embed_builtin_formula(ast,root_fallback,attachments,f2)) ==
            Inl{Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,f2)} : Symbols(ast)} =
            embedded_symbol_eq(ast,root_fallback,attachments,f2)
          +hs_inl: {Inl{Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,f1)} ==
            Inl{Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,f2)} : Symbols(ast)} =
            Equal.trans(Symbols(ast),
              Inl{Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,f1)},
              Formula.symbol(Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,embed_builtin_formula(ast,root_fallback,attachments,f1)),
              Inl{Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,f2)},
              Equal.sym(Symbols(ast),
                Formula.symbol(Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,embed_builtin_formula(ast,root_fallback,attachments,f1)),
                Inl{Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,f1)},hs1),
              Equal.trans(Symbols(ast),
                Formula.symbol(Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,embed_builtin_formula(ast,root_fallback,attachments,f1)),
                Formula.symbol(Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,embed_builtin_formula(ast,root_fallback,attachments,f2)),
                Inl{Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,f2)},
                hs,hs2))
          Equal.cong(LocalId.LocalId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
            FormulaId(ast,root_fallback),x => Inl{x},l1,l2,
            LocalKey.key_unique_at(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),
              c => CompileFamily.row_at(ast,c),l1,l2,
              inl_inj(Builtin.Symbol,CompileInput.ConstraintId<ast>,
                Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,f1),
                Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,f2),
                hs_inl),
              unembed_local_bag(ast,root_fallback,attachments,l1,l2,hb)))
        case Inr{q2}:
          +l1: LocalId.LocalId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)> = l1
          +f1: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>> =
            LocalBank.formula_at(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),c => CompileFamily.row_at(ast,c),l1)
          +hs1: {Formula.symbol(Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,embed_builtin_formula(ast,root_fallback,attachments,f1)) ==
            Inl{Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,f1)} : Symbols(ast)} =
            embedded_symbol_eq(ast,root_fallback,attachments,f1)
          +hs_cross: {Inl{Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,f1)} ==
            Inr{q2} : Symbols(ast)} =
            Equal.trans(Symbols(ast),
              Inl{Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,f1)},
              Formula.symbol(Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,embed_builtin_formula(ast,root_fallback,attachments,f1)),
              Inr{q2},
              Equal.sym(Symbols(ast),
                Formula.symbol(Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,embed_builtin_formula(ast,root_fallback,attachments,f1)),
                Inl{Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,f1)},hs1),
              hs)
          inl_inr_absurd(Builtin.Symbol,CompileInput.ConstraintId<ast>,
            {Inl{l1} == Inr{q2} : FormulaId(ast,root_fallback)},
            Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,f1),
            q2,hs_cross)
    case Inr{q1}:
      match j:
        case Inl{l2}:
          +q1: CompileInput.ConstraintId<ast> = q1
          +l2: LocalId.LocalId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)> = l2
          +f2: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>> =
            LocalBank.formula_at(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),c => CompileFamily.row_at(ast,c),l2)
          +hs2: {Formula.symbol(Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,embed_builtin_formula(ast,root_fallback,attachments,f2)) ==
            Inl{Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,f2)} : Symbols(ast)} =
            embedded_symbol_eq(ast,root_fallback,attachments,f2)
          +hs_cross: {Inr{q1} ==
            Inl{Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,f2)} : Symbols(ast)} =
            Equal.trans(Symbols(ast),Inr{q1},
              Formula.symbol(Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,embed_builtin_formula(ast,root_fallback,attachments,f2)),
              Inl{Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,f2)},
              hs,hs2)
          inr_inl_absurd(Builtin.Symbol,CompileInput.ConstraintId<ast>,
            {Inr{q1} == Inl{l2} : FormulaId(ast,root_fallback)},
            Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,f2),
            q1,hs_cross)
        case Inr{q2}:
          +q1: CompileInput.ConstraintId<ast> = q1
          +q2: CompileInput.ConstraintId<ast> = q2
          Equal.cong(CompileInput.ConstraintId<ast>,FormulaId(ast,root_fallback),
            y => Inr{y},q1,q2,
            inr_inj(Builtin.Symbol,CompileInput.ConstraintId<ast>,q1,q2,hs))

def formulas_literal_key(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast)) ->
    FormulasWF.LiteralKey(Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      FormulaId(ast,root_fallback),
      Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),
      formulas_code(ast,root_fallback,hnodup,attachments)):
  i => j => hs => hb => formulas_literal_key_at(ast,root_fallback,hnodup,attachments,i,j,hs,hb)

# [proof->req~clafer-compile-formulas~1]
# [proof->req~clafer-mcs-formulas~1]
def formulas_well_formed(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast)) ->
    FormulasWF.WellFormed<Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      FormulaId(ast,root_fallback),
      Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),
      formulas_code(ast,root_fallback,hnodup,attachments)>:
  FormulasWF.WellFormed{
    formulas_total_args(ast,root_fallback,hnodup,attachments),
    formulas_literal_key(ast,root_fallback,hnodup,attachments)
  }

# Complete compiled MCS bundle code and certified Model.
# [impl->req~clafer-compile-contract~1]
# [impl->req~clafer-compile-structure~1]
def compile_code(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast)) ->
    Bundle.Code<Occurrence.At(ast),Occurrence.At(ast),
      FormulaId(ast,root_fallback),
      Context.DeclId,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments)>:
  Bundle.Code{
    CompileFamily.family_code(ast,root_fallback),
    CompileFamily.roles_code(ast,root_fallback),
    CompileLabels.labels_code(ast,root_fallback),
    formulas_code(ast,root_fallback,hnodup,attachments)
  }

def compile_from_structure(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    cs: CompileLabels.CertifiedStructure<ast,root_fallback>) ->
    &att: CompileInput.Attachments(ast) ->
      Bundle.Model<Occurrence.At(ast),Occurrence.At(ast),
        FormulaId(ast,root_fallback),
        Context.DeclId,
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Symbols(ast),VocabVertices(ast,att),VocabEdges(ast,att),vocab_arity(ast,att)>:
  match cs:
    case CompileLabels.CertifiedStructure{hnodup,hprim,hroot,huser,attachments,family_valid,cojoining,naming_valid,cr}:
      +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool} = hnodup
      +attachments: CompileInput.Attachments(ast) = attachments
      (attachments,
       Bundle.Model{
         compile_code(ast,root_fallback,hnodup,attachments),
         role_endpoints(ast,root_fallback),
         formulas_admitted(ast,root_fallback,hnodup,attachments),
         Bundle.ValidParts{
           family_valid,
           cojoining,
           naming_valid,
           formulas_well_formed(ast,root_fallback,hnodup,attachments)
         }
       })

# [impl->req~clafer-compile-contract~1]
# [impl->req~clafer-compile-structure~1]
def compile(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    input: CompileInput.Input<ast>) ->
    &att: CompileInput.Attachments(ast) ->
      Bundle.Model<Occurrence.At(ast),Occurrence.At(ast),
        FormulaId(ast,root_fallback),
        Context.DeclId,
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Symbols(ast),VocabVertices(ast,att),VocabEdges(ast,att),vocab_arity(ast,att)>:
  compile_from_structure(ast,root_fallback,CompileLabels.certify_structure(ast,root_fallback,input))

def well_formed_use(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    compiled: &att: CompileInput.Attachments(ast) ->
      Bundle.Model<Occurrence.At(ast),Occurrence.At(ast),
        FormulaId(ast,root_fallback),
        Context.DeclId,
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Symbols(ast),VocabVertices(ast,att),VocabEdges(ast,att),vocab_arity(ast,att)>) ->
    &att: CompileInput.Attachments(ast) ->
      &code: Bundle.Code<Occurrence.At(ast),Occurrence.At(ast),
        FormulaId(ast,root_fallback),
        Context.DeclId,
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Symbols(ast),VocabVertices(ast,att),VocabEdges(ast,att)> ->
        Bundle.Valid(Occurrence.At(ast),Occurrence.At(ast),
          FormulaId(ast,root_fallback),
          Context.DeclId,
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Symbols(ast),VocabVertices(ast,att),VocabEdges(ast,att),code):
  match compiled:
    case (att,model):
      +att: CompileInput.Attachments(ast) = att
      (att,Bundle.model_valid(Occurrence.At(ast),Occurrence.At(ast),
        FormulaId(ast,root_fallback),
        Context.DeclId,
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Symbols(ast),VocabVertices(ast,att),VocabEdges(ast,att),vocab_arity(ast,att),model))

# [proof->req~clafer-compile-contract~1]
def well_formed(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    input: CompileInput.Input<ast>) ->
    &att: CompileInput.Attachments(ast) ->
      &code: Bundle.Code<Occurrence.At(ast),Occurrence.At(ast),
        FormulaId(ast,root_fallback),
        Context.DeclId,
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Symbols(ast),VocabVertices(ast,att),VocabEdges(ast,att)> ->
        Bundle.Valid(Occurrence.At(ast),Occurrence.At(ast),
          FormulaId(ast,root_fallback),
          Context.DeclId,
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Symbols(ast),VocabVertices(ast,att),VocabEdges(ast,att),code):
  well_formed_use(ast,root_fallback,compile(ast,root_fallback,input))

def embed_same_bc(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast),
    +p: Builtin.Symbol,
    +b: Graph.Code<Arity.vertices(p),Arity.edges(p),Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
    +c: Graph.Code<Arity.vertices(p),Arity.edges(p),Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
    same_bc: Graph.Same(Arity.vertices(p),Arity.edges(p),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,b,c)) ->
    Formula.Same(Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      embed_builtin_formula(ast,root_fallback,attachments,Formula.Formula{p,b}),
      embed_builtin_formula(ast,root_fallback,attachments,Formula.Formula{p,c})):
  match b:
    case Graph.Code{Fn.Code{bv},Fn.Code{be}}:
      match c:
        case Graph.Code{Fn.Code{cv},Fn.Code{ce}}:
          match same_bc:
            case (sv,se):
              ({==},(sv,se))

# Declaration completeness: local Shape declarations, inclusions, and source constraints.
def embed_same_along_symbol(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast),
    +p: Builtin.Symbol, -q: Builtin.Symbol, +path: {p == q : Builtin.Symbol},
    +b: Graph.Code<Arity.vertices(p),Arity.edges(p),Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>) ->
    @+c: Graph.Code<Arity.vertices(q),Arity.edges(q),Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>> ->
      Graph.Same(Arity.vertices(q),Arity.edges(q),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Formula.cast(Builtin.Symbol,Arity.vertices,Arity.edges,
          Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          p,q,path,b),c) ->
      Formula.Same(Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        embed_builtin_formula(ast,root_fallback,attachments,Formula.Formula{p,b}),
        embed_builtin_formula(ast,root_fallback,attachments,Formula.Formula{q,c})):
  %h@path : @+c: Graph.Code<Arity.vertices(_),Arity.edges(_),Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>> ->
    Graph.Same(Arity.vertices(_),Arity.edges(_),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Formula.cast(Builtin.Symbol,Arity.vertices,Arity.edges,
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        p,_,h,b),c) ->
    Formula.Same(Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      embed_builtin_formula(ast,root_fallback,attachments,Formula.Formula{p,b}),
      embed_builtin_formula(ast,root_fallback,attachments,Formula.Formula{_,c}))
  c => same_bc => embed_same_bc(ast,root_fallback,attachments,p,b,c,same_bc)

def embed_formula_same(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast),
    +f: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
    +g: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
    same: Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,f,g)) ->
    Formula.Same(Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      embed_builtin_formula(ast,root_fallback,attachments,f),
      embed_builtin_formula(ast,root_fallback,attachments,g)):
  match f:
    case Formula.Formula{p,b}:
      match g:
        case Formula.Formula{q,c}:
          match same:
            case (path,same_bc):
              +p: Builtin.Symbol = p
              +path: {p == q : Builtin.Symbol} = path
              embed_same_along_symbol(ast,root_fallback,attachments,p,q,path,b,c,same_bc)

def lift_complete_to_member(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +c: Occurrence.At(ast),
    +p: Builtin.Symbol,
    +b: Graph.Code<Arity.vertices(p),Arity.edges(p),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
    comp: LocalInventory.CompleteAt(Occurrence.At(ast),
      CompileFamily.family_code(ast,root_fallback),c,Formula.Formula{p,b})) ->
    BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      FormulaId(ast,root_fallback),
      Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),
      formulas_code(ast,root_fallback,hnodup,attachments),
      Inl{p},
      Embed.binding(Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),
        Extension.include(CompileInput.ConstraintId<ast>),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        vocabulary_code(ast,attachments),p,b)):
  match comp:
    case (lid,(f_loc,(hown,(hat,hsame)))):
      +lid: LocalId.LocalId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)> = lid
      +f_loc: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>> = f_loc
      (Inl{lid},
       (embed_builtin_formula(ast,root_fallback,attachments,f_loc),
        (Equal.cong(
           Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
           Formula.Code<Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
           x => embed_builtin_formula(ast,root_fallback,attachments,x),
           f_loc,
           LocalBank.formula_at(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),u => CompileFamily.row_at(ast,u),lid),
           hat),
         embed_formula_same(ast,root_fallback,attachments,f_loc,Formula.Formula{p,b},hsame))))

# [proof->req~clafer-compile-formulas~1]
def shape_declared(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +c: Occurrence.At(ast),
    +p: Builtin.Symbol,
    +b_loc: Graph.Code<Arity.vertices(p),Arity.edges(p),
      Recipe.Classes(Family.shape(Occurrence.At(ast),CompileFamily.row_at(ast,c))),
      Recipe.Maps(Family.shape(Occurrence.At(ast),CompileFamily.row_at(ast,c)))>,
    member: ShapeDeclarations.Entry<Family.shape(Occurrence.At(ast),CompileFamily.row_at(ast,c)),
      Formula.Formula{p,b_loc}>) ->
    BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      FormulaId(ast,root_fallback),
      Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),
      formulas_code(ast,root_fallback,hnodup,attachments),
      Inl{p},
      Embed.binding(Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),
        Extension.include(CompileInput.ConstraintId<ast>),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        vocabulary_code(ast,attachments),p,
        Graph.compose(Arity.vertices(p),Arity.edges(p),
          Recipe.Classes(Family.shape(Occurrence.At(ast),CompileFamily.row_at(ast,c))),
          Recipe.Maps(Family.shape(Occurrence.At(ast),CompileFamily.row_at(ast,c))),
          Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          b_loc,
          LocalBinding.binding(Occurrence.At(ast),Occurrence.At(ast),
            CompileFamily.family_code(ast,root_fallback),
            CompileFamily.roles_code(ast,root_fallback),
            c,CompileFamily.row_at(ast,c),{==})))):
  lift_complete_to_member(ast,root_fallback,hnodup,attachments,c,p,
    Graph.compose(Arity.vertices(p),Arity.edges(p),
      Recipe.Classes(Family.shape(Occurrence.At(ast),CompileFamily.row_at(ast,c))),
      Recipe.Maps(Family.shape(Occurrence.At(ast),CompileFamily.row_at(ast,c))),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      b_loc,
      LocalBinding.binding(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,root_fallback),
        CompileFamily.roles_code(ast,root_fallback),
        c,CompileFamily.row_at(ast,c),{==})),
    LocalInventory.local_complete(Occurrence.At(ast),
      CompileFamily.family_code(ast,root_fallback),
      c,CompileFamily.row_at(ast,c),{==},Formula.Formula{p,b_loc},member))

# [proof->req~clafer-compile-formulas~1]
def inclusion_declared(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +c: Occurrence.At(ast),
    +slot: FamOcc.At(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c)) ->
    BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      FormulaId(ast,root_fallback),
      Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),
      formulas_code(ast,root_fallback,hnodup,attachments),
      Inl{Builtin.Inclusion{}},
      Embed.binding(Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),
        Extension.include(CompileInput.ConstraintId<ast>),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        vocabulary_code(ast,attachments),Builtin.Inclusion{},
        Arrow.inclusion(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,
          Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Builtins.code(),
          Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
            CompileFamily.family_code(ast,root_fallback),
            CompileFamily.roles_code(ast,root_fallback)),
          FamOcc.Inclusion{c,slot}))):
  lift_complete_to_member(ast,root_fallback,hnodup,attachments,c,Builtin.Inclusion{},
    Arrow.inclusion(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Builtins.code(),
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,root_fallback),
        CompileFamily.roles_code(ast,root_fallback)),
      FamOcc.Inclusion{c,slot}),
    LocalInventory.inclusion_complete(Occurrence.At(ast),
      CompileFamily.family_code(ast,root_fallback),c,slot))

# [proof->req~clafer-compile-formulas~1]
def constraint_declared(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>) ->
    BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      FormulaId(ast,root_fallback),
      Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),
      formulas_code(ast,root_fallback,hnodup,attachments),
      Inr{q},
      CompileBinding.binding_code(ast,root_fallback,hnodup,attachments,q)):
  BankCode.contains(Occurrence.At(ast),Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    FormulaId(ast,root_fallback),
    Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),
    formulas_code(ast,root_fallback,hnodup,attachments),
    Inr{q},
    Formula.Formula{Inr{q},CompileBinding.binding_code(ast,root_fallback,hnodup,attachments,q)},
    {==})

def constraint_owner_eq(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +q: CompileInput.ConstraintId<ast>) ->
    {formula_owner(ast,root_fallback,Inr{q}) == CompileInput.constraint_owner(ast,q) :
      Occurrence.At(ast)}:
  {==}

def constraint_binding_eq(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>) ->
    {Formula.binding(Symbols(ast),VocabVertices(ast,attachments),VocabEdges(ast,attachments),
       Occurrence.At(ast),
       FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
       formula_at(ast,root_fallback,hnodup,attachments,Inr{q})) ==
     CompileBinding.binding_code(ast,root_fallback,hnodup,attachments,q) :
     Graph.Code<Support.Vertex(CompileBinding.support_at(ast,attachments,q)),
       Support.Edge(CompileBinding.support_at(ast,attachments,q)),
       Occurrence.At(ast),
       FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>}:
  {==}
