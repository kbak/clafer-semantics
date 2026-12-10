import Base
import ./Id.bend as Id
import ./Bank.bend as LocalBank
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_family/Reference.bend as Reference
import ../mcs_formulas/Code.bend as BankCode
import ../mcs_formulas/Local.bend as LocalDeclarations
import ../mcs_formulas/LocalBinding.bend as LocalBinding
import ../shape/Realization.bend as Realization
import ../shape/Recipe.bend as Recipe
import ../shape/Roles.bend as ShapeRoles
import ../shape/Slots.bend as Slots
import ../shape_diagram/Bindings.bend as Bindings
import ../shape_diagram/Declarations.bend as ShapeDeclarations
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../../FormalCD/structure/Arrow.bend as Arrow
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/vocabulary/Builtins.bend as Builtins
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../FormalCD/vocabulary/FormulaEquality.bend as FormulaEquality
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# Both directions of the generated local declaration inventory (SoSyM Figure 16,
# Table 4, §5.5 and §6.2.4; Clafer.Compile.local_complete):
# 1. inclusion_complete & local_complete: every guarded inclusion and every
#    local Shape declaration is generated with its exact owner and full binding.
# 2. classify: every LocalId is either a guarded super inclusion or a
#    translated local Shape declaration in Local.Entry.

def formula_with_row(-C: Data, +family: Family.Code<C>, +id: Id.LocalId<C,family>, +row: Family.Row<C>) ->
    Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,family>>:
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      match id:
        case Id.SetValued{c,map,ordinary}:
          Formula.Formula{Builtin.SetValued{},Arrow.set_valued(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,Builtins.code(),LocalBank.role_graph(C,root,lookup),Occurrence.Ordinary{c,map})}
        case Id.Multiplicity{c,Family.MapBox{slot}}:
          Formula.Formula{Builtin.TargetMultiplicity{LocalBank.slot_range(C,row,Slots.Enabled(Reference.present(C,Family.parent(C,lookup(c)))),Slots.Enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(c))))),slot)},
            Arrow.binding(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.role_graph(C,root,lookup),Occurrence.Ordinary{c,Family.MapBox{slot}})}
        case Id.Inclusion{c,slot}:
          Formula.Formula{Builtin.Inclusion{},Arrow.inclusion(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,Builtins.code(),LocalBank.role_graph(C,root,lookup),Occurrence.Inclusion{c,slot})}
        case Id.Inverse{c,parent}:
          Formula.Formula{Builtin.Inverse{},Graph.compose(Arity.Opposite,Bool,Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
            LocalBank.inverse_local(C,lookup,c,parent),LocalBank.role_binding(C,root,lookup,c))}
        case Id.Commutation{c,parent,reference}:
          Formula.Formula{Builtin.Commutation{},Graph.compose(Arity.Triangle,Arity.TriangleEdge,Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
            LocalBank.triangle_local(C,lookup,c,parent,reference),LocalBank.role_binding(C,root,lookup,c))}
        case Id.LiteralKey{c,set,parent}:
          Formula.Formula{Builtin.KeyFamily{2n},Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
            LocalBank.key_local(C,lookup,c,set,parent),LocalBank.role_binding(C,root,lookup,c))}

def formula_with_row_at(-C: Data, +family: Family.Code<C>, +id: Id.LocalId<C,family>, +row: Family.Row<C>,
    same: LocalBinding.RowAt(C,family,Id.owner(C,family,id),row)) ->
    Fn.At(Id.LocalId<C,family>,Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,family>>,
      LocalBank.formulas(C,family),id,formula_with_row(C,family,id,row)):
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      match id:
        case Id.SetValued{c,map,ordinary}: {==}
        case Id.Multiplicity{c,Family.MapBox{slot}}:
          Equal.cong(Family.Row<C>,Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>>,
            r => Formula.Formula{Builtin.TargetMultiplicity{LocalBank.slot_range(C,r,Slots.Enabled(Reference.present(C,Family.parent(C,lookup(c)))),Slots.Enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(c))))),slot)},
              Arrow.binding(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.role_graph(C,root,lookup),Occurrence.Ordinary{c,Family.MapBox{slot}})},
            row,lookup(c),same)
        case Id.Inclusion{c,slot}: {==}
        case Id.Inverse{c,parent}: {==}
        case Id.Commutation{c,parent,reference}: {==}
        case Id.LiteralKey{c,set,parent}: {==}

# [impl->req~clafer-compile-formulas~1]
type Origin<-C: Data, -family: Family.Code<C>, -id: Id.LocalId<C,family>,
            -row: Family.Row<C>, -same: LocalBinding.RowAt(C,family,Id.owner(C,family,id),row)> is Type:
  SuperInclusion{+owner: C, +slot: Occurrence.At(C,family,owner),
    same_id: {id == Id.Inclusion{owner,slot} : Id.LocalId<C,family>}}
  LocalShape{entry: LocalDeclarations.Entry<C,C,family,LocalBank.roles(C,family),
    Id.owner(C,family,id),row,same,formula_with_row(C,family,id,row)>}

def CompleteAt(-C: Data, +family: Family.Code<C>, +c: C,
    +target: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,family>>) -> Type:
  &id: Id.LocalId<C,family> -> &f: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,family>> ->
    ({Id.owner(C,family,id) == c : C} &
     (Fn.At(Id.LocalId<C,family>,Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,family>>,LocalBank.formulas(C,family),id,f) &
      Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,family>,f,target)))

# [proof->req~clafer-compile-formulas~1]
def inclusion_complete(-C: Data, +family: Family.Code<C>, +c: C, +slot: Occurrence.At(C,family,c)) ->
    CompleteAt(C,family,c,Formula.Formula{Builtin.Inclusion{},
      Arrow.inclusion(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,C,Occurrence.MapId<C,family>,
        Builtins.code(),LocalBank.graph(C,family),Occurrence.Inclusion{c,slot})}):
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      +f: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>> =
        Formula.Formula{Builtin.Inclusion{},Arrow.inclusion(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,Builtins.code(),LocalBank.role_graph(C,root,lookup),Occurrence.Inclusion{c,slot})}
      (Id.Inclusion{c,slot},(f,({==},({==},Formula.refl(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,f)))))

def unary_same_v(-V: Data, -f: Arity.Unary -> V, -g: Arity.Unary -> V,
    hs: {f(Arity.Source{}) == g(Arity.Source{}) : V},
    ht: {f(Arity.Target{}) == g(Arity.Target{}) : V}, +x: Arity.Unary) -> {f(x) == g(x) : V}:
  match x:
    case Arity.Source{}: hs
    case Arity.Target{}: ht

def unary_same_e(-E: Data, -f: Unit -> E, -g: Unit -> E,
    he: {f(Unit{}) == g(Unit{}) : E}, +u: Unit) -> {f(u) == g(u) : E}:
  match u:
    case Unit{}: he

def UnarySame(-V: Data, -E: Data, b1: Graph.Code<Arity.Unary,Unit,V,E>, b2: Graph.Code<Arity.Unary,Unit,V,E>) -> Type:
  match b1 b2:
    case Graph.Code{Fn.Code{v1},Fn.Code{e1}} Graph.Code{Fn.Code{v2},Fn.Code{e2}}:
      ({v1(Arity.Source{}) == v2(Arity.Source{}) : V} &
       ({v1(Arity.Target{}) == v2(Arity.Target{}) : V} &
        {e1(Unit{}) == e2(Unit{}) : E}))

def unary_same(-V: Data, -E: Data, +b1: Graph.Code<Arity.Unary,Unit,V,E>, +b2: Graph.Code<Arity.Unary,Unit,V,E>,
    eqs: UnarySame(V,E,b1,b2)) -> Graph.Same(Arity.Unary,Unit,V,E,b1,b2):
  match b1 b2:
    case Graph.Code{Fn.Code{v1},Fn.Code{e1}} Graph.Code{Fn.Code{v2},Fn.Code{e2}}:
      match eqs:
        case (hs,(ht,he)):
          (unary_same_v(V,v1,v2,hs,ht),unary_same_e(E,e1,e2,he))

def opp_same_v(-V: Data, -f: Arity.Opposite -> V, -g: Arity.Opposite -> V,
    hl: {f(Arity.Left{}) == g(Arity.Left{}) : V},
    hr: {f(Arity.Right{}) == g(Arity.Right{}) : V}, +x: Arity.Opposite) -> {f(x) == g(x) : V}:
  match x:
    case Arity.Left{}: hl
    case Arity.Right{}: hr

def opp_same_e(-E: Data, -f: Bool -> E, -g: Bool -> E,
    hf: {f(False{}) == g(False{}) : E},
    ht: {f(True{}) == g(True{}) : E}, +e: Bool) -> {f(e) == g(e) : E}:
  match e:
    case False{}: hf
    case True{}: ht

def OppSame(-V: Data, -E: Data, b1: Graph.Code<Arity.Opposite,Bool,V,E>, b2: Graph.Code<Arity.Opposite,Bool,V,E>) -> Type:
  match b1 b2:
    case Graph.Code{Fn.Code{v1},Fn.Code{e1}} Graph.Code{Fn.Code{v2},Fn.Code{e2}}:
      ({v1(Arity.Left{}) == v2(Arity.Left{}) : V} &
       ({v1(Arity.Right{}) == v2(Arity.Right{}) : V} &
        ({e1(False{}) == e2(False{}) : E} &
         {e1(True{}) == e2(True{}) : E})))

def opp_same(-V: Data, -E: Data, +b1: Graph.Code<Arity.Opposite,Bool,V,E>, +b2: Graph.Code<Arity.Opposite,Bool,V,E>,
    eqs: OppSame(V,E,b1,b2)) -> Graph.Same(Arity.Opposite,Bool,V,E,b1,b2):
  match b1 b2:
    case Graph.Code{Fn.Code{v1},Fn.Code{e1}} Graph.Code{Fn.Code{v2},Fn.Code{e2}}:
      match eqs:
        case (hl,(hr,(hf,ht))):
          (opp_same_v(V,v1,v2,hl,hr),opp_same_e(E,e1,e2,hf,ht))

def tri_same_v(-V: Data, -f: Arity.Triangle -> V, -g: Arity.Triangle -> V,
    h1: {f(Arity.First{}) == g(Arity.First{}) : V},
    h2: {f(Arity.Middle{}) == g(Arity.Middle{}) : V},
    h3: {f(Arity.Last{}) == g(Arity.Last{}) : V}, +x: Arity.Triangle) -> {f(x) == g(x) : V}:
  match x:
    case Arity.First{}: h1
    case Arity.Middle{}: h2
    case Arity.Last{}: h3

def tri_same_e(-E: Data, -f: Arity.TriangleEdge -> E, -g: Arity.TriangleEdge -> E,
    h1: {f(Arity.FirstArrow{}) == g(Arity.FirstArrow{}) : E},
    h2: {f(Arity.SecondArrow{}) == g(Arity.SecondArrow{}) : E},
    h3: {f(Arity.DirectArrow{}) == g(Arity.DirectArrow{}) : E}, +e: Arity.TriangleEdge) -> {f(e) == g(e) : E}:
  match e:
    case Arity.FirstArrow{}: h1
    case Arity.SecondArrow{}: h2
    case Arity.DirectArrow{}: h3

def TriSame(-V: Data, -E: Data, b1: Graph.Code<Arity.Triangle,Arity.TriangleEdge,V,E>, b2: Graph.Code<Arity.Triangle,Arity.TriangleEdge,V,E>) -> Type:
  match b1 b2:
    case Graph.Code{Fn.Code{v1},Fn.Code{e1}} Graph.Code{Fn.Code{v2},Fn.Code{e2}}:
      ({v1(Arity.First{}) == v2(Arity.First{}) : V} &
       ({v1(Arity.Middle{}) == v2(Arity.Middle{}) : V} &
        ({v1(Arity.Last{}) == v2(Arity.Last{}) : V} &
         ({e1(Arity.FirstArrow{}) == e2(Arity.FirstArrow{}) : E} &
          ({e1(Arity.SecondArrow{}) == e2(Arity.SecondArrow{}) : E} &
           {e1(Arity.DirectArrow{}) == e2(Arity.DirectArrow{}) : E})))))

def tri_same(-V: Data, -E: Data, +b1: Graph.Code<Arity.Triangle,Arity.TriangleEdge,V,E>, +b2: Graph.Code<Arity.Triangle,Arity.TriangleEdge,V,E>,
    eqs: TriSame(V,E,b1,b2)) -> Graph.Same(Arity.Triangle,Arity.TriangleEdge,V,E,b1,b2):
  match b1 b2:
    case Graph.Code{Fn.Code{v1},Fn.Code{e1}} Graph.Code{Fn.Code{v2},Fn.Code{e2}}:
      match eqs:
        case (h1,(h2,(h3,(e1q,(e2q,e3q))))):
          (tri_same_v(V,v1,v2,h1,h2,h3),tri_same_e(E,e1,e2,e1q,e2q,e3q))

def key_same_v(-V: Data, -f: Arity.Fan<Index.At(2n)> -> V, -g: Arity.Fan<Index.At(2n)> -> V,
    hc: {f(Arity.Center{}) == g(Arity.Center{}) : V},
    h0: {f(Arity.Member{Index.ZeroIndex{}}) == g(Arity.Member{Index.ZeroIndex{}}) : V},
    h1: {f(Arity.Member{Index.NextIndex{Index.ZeroIndex{}}}) == g(Arity.Member{Index.NextIndex{Index.ZeroIndex{}}}) : V},
    +x: Arity.Fan<Index.At(2n)>) -> {f(x) == g(x) : V}:
  match x:
    case Arity.Center{}: hc
    case Arity.Member{Index.ZeroIndex{}}: h0
    case Arity.Member{Index.NextIndex{Index.ZeroIndex{}}}: h1
    case Arity.Member{Index.NextIndex{Index.NextIndex{empty}}}: Index.absurd({f(Arity.Member{Index.NextIndex{Index.NextIndex{empty}}}) == g(Arity.Member{Index.NextIndex{Index.NextIndex{empty}}}) : V},empty)

def key_same_e(-E: Data, -f: Index.At(2n) -> E, -g: Index.At(2n) -> E,
    h0: {f(Index.ZeroIndex{}) == g(Index.ZeroIndex{}) : E},
    h1: {f(Index.NextIndex{Index.ZeroIndex{}}) == g(Index.NextIndex{Index.ZeroIndex{}}) : E},
    +e: Index.At(2n)) -> {f(e) == g(e) : E}:
  match e:
    case Index.ZeroIndex{}: h0
    case Index.NextIndex{Index.ZeroIndex{}}: h1
    case Index.NextIndex{Index.NextIndex{empty}}: Index.absurd({f(Index.NextIndex{Index.NextIndex{empty}}) == g(Index.NextIndex{Index.NextIndex{empty}}) : E},empty)

def KeySame(-V: Data, -E: Data, b1: Graph.Code<Arity.Fan<Index.At(2n)>,Index.At(2n),V,E>, b2: Graph.Code<Arity.Fan<Index.At(2n)>,Index.At(2n),V,E>) -> Type:
  match b1 b2:
    case Graph.Code{Fn.Code{v1},Fn.Code{e1}} Graph.Code{Fn.Code{v2},Fn.Code{e2}}:
      ({v1(Arity.Center{}) == v2(Arity.Center{}) : V} &
       ({v1(Arity.Member{Index.ZeroIndex{}}) == v2(Arity.Member{Index.ZeroIndex{}}) : V} &
        ({v1(Arity.Member{Index.NextIndex{Index.ZeroIndex{}}}) == v2(Arity.Member{Index.NextIndex{Index.ZeroIndex{}}}) : V} &
         ({e1(Index.ZeroIndex{}) == e2(Index.ZeroIndex{}) : E} &
          {e1(Index.NextIndex{Index.ZeroIndex{}}) == e2(Index.NextIndex{Index.ZeroIndex{}}) : E}))))

def key_same(-V: Data, -E: Data, +b1: Graph.Code<Arity.Fan<Index.At(2n)>,Index.At(2n),V,E>, +b2: Graph.Code<Arity.Fan<Index.At(2n)>,Index.At(2n),V,E>,
    eqs: KeySame(V,E,b1,b2)) -> Graph.Same(Arity.Fan<Index.At(2n)>,Index.At(2n),V,E,b1,b2):
  match b1 b2:
    case Graph.Code{Fn.Code{v1},Fn.Code{e1}} Graph.Code{Fn.Code{v2},Fn.Code{e2}}:
      match eqs:
        case (hc,(h0,(h1,(e0,e1q)))):
          (key_same_v(V,v1,v2,hc,h0,h1),key_same_e(E,e1,e2,e0,e1q))

def enabled_unique_true(+u1: Unit, +u2: Unit) -> {u1 == u2 : Unit}:
  match u1 u2:
    case Unit{} Unit{}: {==}

def enabled_unique_fn(-b: Bool, ok: {True{} == b : Bool}) ->
    @+u1: Slots.Enabled(b) -> @+u2: Slots.Enabled(b) -> {u1 == u2 : Slots.Enabled(b)}:
  %ok : @+u1: Slots.Enabled(_) -> @+u2: Slots.Enabled(_) -> {u1 == u2 : Slots.Enabled(_)}
  u1 => u2 => enabled_unique_true(u1,u2)

def enabled_unique(-b: Bool, ok: {b == True{} : Bool}, +u1: Slots.Enabled(b), +u2: Slots.Enabled(b)) ->
    {u1 == u2 : Slots.Enabled(b)}:
  enabled_unique_fn(b,Equal.sym(Bool,b,True{},ok))(u1,u2)

def set_ref_unit_fn(-k: Syntax.DeclKind, rev: {Syntax.ReferenceSet{} == k : Syntax.DeclKind}) ->
    @+set: Slots.Enabled(ShapeDeclarations.is_set(k)) -> @+u: Slots.Enabled(ShapeRoles.reference(k)) ->
      {u == ShapeDeclarations.set_reference(k,set) : Slots.Enabled(ShapeRoles.reference(k))}:
  %rev : @+set: Slots.Enabled(ShapeDeclarations.is_set(_)) -> @+u: Slots.Enabled(ShapeRoles.reference(_)) ->
    {u == ShapeDeclarations.set_reference(_,set) : Slots.Enabled(ShapeRoles.reference(_))}
  set => u => enabled_unique_true(u,set)

def set_ref_unit(-k: Syntax.DeclKind, s_eq: {k == Syntax.ReferenceSet{} : Syntax.DeclKind},
    +set: Slots.Enabled(ShapeDeclarations.is_set(k)), +u: Slots.Enabled(ShapeRoles.reference(k))) ->
    {u == ShapeDeclarations.set_reference(k,set) : Slots.Enabled(ShapeRoles.reference(k))}:
  set_ref_unit_fn(k,Equal.sym(Syntax.DeclKind,k,Syntax.ReferenceSet{},s_eq))(set,u)

def mode_ordinary(+m: Metadata.Mode, ok: {Id.is_ordinary(m) == True{} : Bool}) ->
    {m == Metadata.Ordinary{} : Metadata.Mode}:
  match m:
    case Metadata.Ordinary{}: {==}
    case Metadata.Bag{}: Index.absurd({Metadata.Bag{} == Metadata.Ordinary{} : Metadata.Mode},Id.to_enabled(False{},ok))
    case Metadata.Inclusion{}: Index.absurd({Metadata.Inclusion{} == Metadata.Ordinary{} : Metadata.Mode},Id.to_enabled(False{},ok))

def cast_map(-C: Data, -r1: Family.Row<C>, -r2: Family.Row<C>, eq: {r1 == r2 : Family.Row<C>},
    edge: Recipe.Maps(Family.shape(C,r1))) -> Recipe.Maps(Family.shape(C,r2)):
  %eq : Recipe.Maps(Family.shape(C,_))
  edge

def cast_map_mode(-C: Data, -r1: Family.Row<C>, -r2: Family.Row<C>, +eq: {r1 == r2 : Family.Row<C>}) ->
    @-e: Recipe.Maps(Family.shape(C,r1)) ->
    {Realization.expected(Family.shape(C,r2),cast_map(C,r1,r2,eq,e)) ==
     Realization.expected(Family.shape(C,r1),e) : Metadata.Mode}:
  %h@eq : @-e: Recipe.Maps(Family.shape(C,r1)) ->
    {Realization.expected(Family.shape(C,_),cast_map(C,r1,_,h,e)) ==
     Realization.expected(Family.shape(C,r1),e) : Metadata.Mode}
  e => {==}

def set_eqs_fn(-C: Data, -root: C, -lookup: C -> Family.Row<C>, -c: C,
    -row: Family.Row<C>, rev: {lookup(c) == row : Family.Row<C>}) ->
    @-e: Recipe.Maps(Family.shape(C,row)) ->
    UnarySame(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
      Arrow.set_valued(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,Builtins.code(),LocalBank.role_graph(C,root,lookup),Occurrence.Ordinary{c,Family.MapBox{cast_map(C,row,lookup(c),Equal.sym(Family.Row<C>,lookup(c),row,rev),e)}}),
      Graph.compose(Arity.Unary,Unit,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        Arrow.set_valued(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),Builtins.code(),Recipe.graph(Family.shape(C,row)),e),
        LocalBinding.binding(C,C,Family.Code{root,Fn.Code{lookup}},LocalBank.roles(C,Family.Code{root,Fn.Code{lookup}}),c,row,Equal.sym(Family.Row<C>,lookup(c),row,rev)))):
  %h@rev : @-e: Recipe.Maps(Family.shape(C,_)) ->
    UnarySame(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
      Arrow.set_valued(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,Builtins.code(),LocalBank.role_graph(C,root,lookup),Occurrence.Ordinary{c,Family.MapBox{cast_map(C,_,lookup(c),Equal.sym(Family.Row<C>,lookup(c),_,h),e)}}),
      Graph.compose(Arity.Unary,Unit,Recipe.Classes(Family.shape(C,_)),Recipe.Maps(Family.shape(C,_)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        Arrow.set_valued(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,Recipe.Classes(Family.shape(C,_)),Recipe.Maps(Family.shape(C,_)),Builtins.code(),Recipe.graph(Family.shape(C,_)),e),
        LocalBinding.binding(C,C,Family.Code{root,Fn.Code{lookup}},LocalBank.roles(C,Family.Code{root,Fn.Code{lookup}}),c,_,Equal.sym(Family.Row<C>,lookup(c),_,h))))
  e => ({==},({==},{==}))

def mult_eqs_fn(-C: Data, -root: C, -lookup: C -> Family.Row<C>, -c: C,
    -row: Family.Row<C>, rev: {lookup(c) == row : Family.Row<C>}) ->
    @-e: Recipe.Maps(Family.shape(C,row)) ->
    UnarySame(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
      Arrow.binding(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.role_graph(C,root,lookup),Occurrence.Ordinary{c,Family.MapBox{cast_map(C,row,lookup(c),Equal.sym(Family.Row<C>,lookup(c),row,rev),e)}}),
      Graph.compose(Arity.Unary,Unit,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        Arrow.binding(Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),Recipe.graph(Family.shape(C,row)),e),
        LocalBinding.binding(C,C,Family.Code{root,Fn.Code{lookup}},LocalBank.roles(C,Family.Code{root,Fn.Code{lookup}}),c,row,Equal.sym(Family.Row<C>,lookup(c),row,rev)))):
  %h@rev : @-e: Recipe.Maps(Family.shape(C,_)) ->
    UnarySame(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
      Arrow.binding(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.role_graph(C,root,lookup),Occurrence.Ordinary{c,Family.MapBox{cast_map(C,_,lookup(c),Equal.sym(Family.Row<C>,lookup(c),_,h),e)}}),
      Graph.compose(Arity.Unary,Unit,Recipe.Classes(Family.shape(C,_)),Recipe.Maps(Family.shape(C,_)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        Arrow.binding(Recipe.Classes(Family.shape(C,_)),Recipe.Maps(Family.shape(C,_)),Recipe.graph(Family.shape(C,_)),e),
        LocalBinding.binding(C,C,Family.Code{root,Fn.Code{lookup}},LocalBank.roles(C,Family.Code{root,Fn.Code{lookup}}),c,_,Equal.sym(Family.Row<C>,lookup(c),_,h))))
  e => ({==},({==},{==}))

def sym_sym(-T: Data, -x: T, -y: T, +p: {x == y : T}) ->
    {Equal.sym(T,y,x,Equal.sym(T,x,y,p)) == p : {x == y : T}}:
  %h@p : {Equal.sym(T,_,x,Equal.sym(T,x,_,h)) == h : {x == _ : T}}
  {==}

def set_eqs(-C: Data, -root: C, -lookup: C -> Family.Row<C>, -c: C,
    -row: Family.Row<C>, +same: {row == lookup(c) : Family.Row<C>}, -e: Recipe.Maps(Family.shape(C,row))) ->
    UnarySame(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
      Arrow.set_valued(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,Builtins.code(),LocalBank.role_graph(C,root,lookup),Occurrence.Ordinary{c,Family.MapBox{cast_map(C,row,lookup(c),same,e)}}),
      Graph.compose(Arity.Unary,Unit,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        Arrow.set_valued(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),Builtins.code(),Recipe.graph(Family.shape(C,row)),e),
        LocalBinding.binding(C,C,Family.Code{root,Fn.Code{lookup}},LocalBank.roles(C,Family.Code{root,Fn.Code{lookup}}),c,row,same))):
  %sym_sym(Family.Row<C>,row,lookup(c),same) :
    UnarySame(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
      Arrow.set_valued(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,Builtins.code(),LocalBank.role_graph(C,root,lookup),Occurrence.Ordinary{c,Family.MapBox{cast_map(C,row,lookup(c),_,e)}}),
      Graph.compose(Arity.Unary,Unit,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        Arrow.set_valued(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),Builtins.code(),Recipe.graph(Family.shape(C,row)),e),
        LocalBinding.binding(C,C,Family.Code{root,Fn.Code{lookup}},LocalBank.roles(C,Family.Code{root,Fn.Code{lookup}}),c,row,_)))
  set_eqs_fn(C,root,lookup,c,row,Equal.sym(Family.Row<C>,row,lookup(c),same))(e)

def mult_eqs(-C: Data, -root: C, -lookup: C -> Family.Row<C>, -c: C,
    -row: Family.Row<C>, +same: {row == lookup(c) : Family.Row<C>}, -e: Recipe.Maps(Family.shape(C,row))) ->
    UnarySame(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
      Arrow.binding(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.role_graph(C,root,lookup),Occurrence.Ordinary{c,Family.MapBox{cast_map(C,row,lookup(c),same,e)}}),
      Graph.compose(Arity.Unary,Unit,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        Arrow.binding(Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),Recipe.graph(Family.shape(C,row)),e),
        LocalBinding.binding(C,C,Family.Code{root,Fn.Code{lookup}},LocalBank.roles(C,Family.Code{root,Fn.Code{lookup}}),c,row,same))):
  %sym_sym(Family.Row<C>,row,lookup(c),same) :
    UnarySame(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
      Arrow.binding(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.role_graph(C,root,lookup),Occurrence.Ordinary{c,Family.MapBox{cast_map(C,row,lookup(c),_,e)}}),
      Graph.compose(Arity.Unary,Unit,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        Arrow.binding(Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),Recipe.graph(Family.shape(C,row)),e),
        LocalBinding.binding(C,C,Family.Code{root,Fn.Code{lookup}},LocalBank.roles(C,Family.Code{root,Fn.Code{lookup}}),c,row,_)))
  mult_eqs_fn(C,root,lookup,c,row,Equal.sym(Family.Row<C>,row,lookup(c),same))(e)

def opp_eqs_fn(-C: Data, -root: C, -lookup: C -> Family.Row<C>, +c: C,
    -row: Family.Row<C>, rev: {lookup(c) == row : Family.Row<C>}) ->
    @+p_eq: Id.ParentAt(C,Family.Code{root,Fn.Code{lookup}},c) ->
    @+parent: Slots.Enabled(Reference.present(C,Family.parent(C,row))) ->
    OppSame(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
      Graph.compose(Arity.Opposite,Bool,Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        LocalBank.inverse_local(C,lookup,c,p_eq),LocalBank.role_binding(C,root,lookup,c)),
      Graph.compose(Arity.Opposite,Bool,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        Bindings.inverse(Family.shape(C,row),parent),
        LocalBinding.binding(C,C,Family.Code{root,Fn.Code{lookup}},LocalBank.roles(C,Family.Code{root,Fn.Code{lookup}}),c,row,Equal.sym(Family.Row<C>,lookup(c),row,rev)))):
  %h@rev : @+p_eq: Id.ParentAt(C,Family.Code{root,Fn.Code{lookup}},c) ->
    @+parent: Slots.Enabled(Reference.present(C,Family.parent(C,_))) ->
    OppSame(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
      Graph.compose(Arity.Opposite,Bool,Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        LocalBank.inverse_local(C,lookup,c,p_eq),LocalBank.role_binding(C,root,lookup,c)),
      Graph.compose(Arity.Opposite,Bool,Recipe.Classes(Family.shape(C,_)),Recipe.Maps(Family.shape(C,_)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        Bindings.inverse(Family.shape(C,_),parent),
        LocalBinding.binding(C,C,Family.Code{root,Fn.Code{lookup}},LocalBank.roles(C,Family.Code{root,Fn.Code{lookup}}),c,_,Equal.sym(Family.Row<C>,lookup(c),_,h))))
  p_eq => parent =>
    ({==},({==},
      (Equal.cong(Slots.Enabled(Reference.present(C,Family.parent(C,lookup(c)))),Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
         u => Occurrence.Ordinary{c,Family.MapBox{Slots.HeadMap{u}}},Id.to_enabled(Reference.present(C,Family.parent(C,lookup(c))),p_eq),parent,
         enabled_unique(Reference.present(C,Family.parent(C,lookup(c))),p_eq,Id.to_enabled(Reference.present(C,Family.parent(C,lookup(c))),p_eq),parent)),
       Equal.cong(Slots.Enabled(Reference.present(C,Family.parent(C,lookup(c)))),Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
         u => Occurrence.Ordinary{c,Family.MapBox{Slots.ParentMap{u}}},Id.to_enabled(Reference.present(C,Family.parent(C,lookup(c))),p_eq),parent,
         enabled_unique(Reference.present(C,Family.parent(C,lookup(c))),p_eq,Id.to_enabled(Reference.present(C,Family.parent(C,lookup(c))),p_eq),parent)))))

def opp_eqs(-C: Data, -root: C, -lookup: C -> Family.Row<C>, +c: C,
    -row: Family.Row<C>, +same: {row == lookup(c) : Family.Row<C>},
    +p_eq: Id.ParentAt(C,Family.Code{root,Fn.Code{lookup}},c),
    +parent: Slots.Enabled(Reference.present(C,Family.parent(C,row)))) ->
    OppSame(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
      Graph.compose(Arity.Opposite,Bool,Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        LocalBank.inverse_local(C,lookup,c,p_eq),LocalBank.role_binding(C,root,lookup,c)),
      Graph.compose(Arity.Opposite,Bool,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        Bindings.inverse(Family.shape(C,row),parent),
        LocalBinding.binding(C,C,Family.Code{root,Fn.Code{lookup}},LocalBank.roles(C,Family.Code{root,Fn.Code{lookup}}),c,row,same))):
  %sym_sym(Family.Row<C>,row,lookup(c),same) :
    OppSame(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
      Graph.compose(Arity.Opposite,Bool,Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        LocalBank.inverse_local(C,lookup,c,p_eq),LocalBank.role_binding(C,root,lookup,c)),
      Graph.compose(Arity.Opposite,Bool,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        Bindings.inverse(Family.shape(C,row),parent),
        LocalBinding.binding(C,C,Family.Code{root,Fn.Code{lookup}},LocalBank.roles(C,Family.Code{root,Fn.Code{lookup}}),c,row,_)))
  opp_eqs_fn(C,root,lookup,c,row,Equal.sym(Family.Row<C>,row,lookup(c),same))(p_eq,parent)

def tri_eqs_fn(-C: Data, -root: C, -lookup: C -> Family.Row<C>, +c: C,
    -row: Family.Row<C>, rev: {lookup(c) == row : Family.Row<C>}) ->
    @+p_eq: Id.ParentAt(C,Family.Code{root,Fn.Code{lookup}},c) ->
    @+r_eq: Id.ReferenceAt(C,Family.Code{root,Fn.Code{lookup}},c) ->
    @+parent: Slots.Enabled(Reference.present(C,Family.parent(C,row))) ->
    @+reference: Slots.Enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,row)))) ->
    TriSame(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
      Graph.compose(Arity.Triangle,Arity.TriangleEdge,Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        LocalBank.triangle_local(C,lookup,c,p_eq,r_eq),LocalBank.role_binding(C,root,lookup,c)),
      Graph.compose(Arity.Triangle,Arity.TriangleEdge,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        Bindings.triangle(Family.shape(C,row),parent,reference),
        LocalBinding.binding(C,C,Family.Code{root,Fn.Code{lookup}},LocalBank.roles(C,Family.Code{root,Fn.Code{lookup}}),c,row,Equal.sym(Family.Row<C>,lookup(c),row,rev)))):
  %h@rev : @+p_eq: Id.ParentAt(C,Family.Code{root,Fn.Code{lookup}},c) ->
    @+r_eq: Id.ReferenceAt(C,Family.Code{root,Fn.Code{lookup}},c) ->
    @+parent: Slots.Enabled(Reference.present(C,Family.parent(C,_))) ->
    @+reference: Slots.Enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,_)))) ->
    TriSame(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
      Graph.compose(Arity.Triangle,Arity.TriangleEdge,Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        LocalBank.triangle_local(C,lookup,c,p_eq,r_eq),LocalBank.role_binding(C,root,lookup,c)),
      Graph.compose(Arity.Triangle,Arity.TriangleEdge,Recipe.Classes(Family.shape(C,_)),Recipe.Maps(Family.shape(C,_)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        Bindings.triangle(Family.shape(C,_),parent,reference),
        LocalBinding.binding(C,C,Family.Code{root,Fn.Code{lookup}},LocalBank.roles(C,Family.Code{root,Fn.Code{lookup}}),c,_,Equal.sym(Family.Row<C>,lookup(c),_,h))))
  p_eq => r_eq => parent => reference =>
    ({==},({==},({==},
      (Equal.cong(Slots.Enabled(Reference.present(C,Family.parent(C,lookup(c)))),Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
         u => Occurrence.Ordinary{c,Family.MapBox{Slots.HeadMap{u}}},Id.to_enabled(Reference.present(C,Family.parent(C,lookup(c))),p_eq),parent,
         enabled_unique(Reference.present(C,Family.parent(C,lookup(c))),p_eq,Id.to_enabled(Reference.present(C,Family.parent(C,lookup(c))),p_eq),parent)),
       (Equal.cong(Slots.Enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(c))))),Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
          u => Occurrence.Ordinary{c,Family.MapBox{Slots.DereferenceMap{u}}},Id.to_enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(c)))),r_eq),reference,
          enabled_unique(ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(c)))),r_eq,Id.to_enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(c)))),r_eq),reference)),
        Equal.trans(Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
          Occurrence.Ordinary{c,Family.MapBox{Slots.TargetMap{Id.to_enabled(Reference.present(C,Family.parent(C,lookup(c))),p_eq),Id.to_enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(c)))),r_eq)}}},
          Occurrence.Ordinary{c,Family.MapBox{Slots.TargetMap{parent,Id.to_enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(c)))),r_eq)}}},
          Occurrence.Ordinary{c,Family.MapBox{Slots.TargetMap{parent,reference}}},
          Equal.cong(Slots.Enabled(Reference.present(C,Family.parent(C,lookup(c)))),Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
            u => Occurrence.Ordinary{c,Family.MapBox{Slots.TargetMap{u,Id.to_enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(c)))),r_eq)}}},
            Id.to_enabled(Reference.present(C,Family.parent(C,lookup(c))),p_eq),parent,
            enabled_unique(Reference.present(C,Family.parent(C,lookup(c))),p_eq,Id.to_enabled(Reference.present(C,Family.parent(C,lookup(c))),p_eq),parent)),
          Equal.cong(Slots.Enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(c))))),Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
            u => Occurrence.Ordinary{c,Family.MapBox{Slots.TargetMap{parent,u}}},
            Id.to_enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(c)))),r_eq),reference,
            enabled_unique(ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(c)))),r_eq,Id.to_enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(c)))),r_eq),reference))))))))

def tri_eqs(-C: Data, -root: C, -lookup: C -> Family.Row<C>, +c: C,
    -row: Family.Row<C>, +same: {row == lookup(c) : Family.Row<C>},
    +p_eq: Id.ParentAt(C,Family.Code{root,Fn.Code{lookup}},c),
    +r_eq: Id.ReferenceAt(C,Family.Code{root,Fn.Code{lookup}},c),
    +parent: Slots.Enabled(Reference.present(C,Family.parent(C,row))),
    +reference: Slots.Enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,row))))) ->
    TriSame(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
      Graph.compose(Arity.Triangle,Arity.TriangleEdge,Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        LocalBank.triangle_local(C,lookup,c,p_eq,r_eq),LocalBank.role_binding(C,root,lookup,c)),
      Graph.compose(Arity.Triangle,Arity.TriangleEdge,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        Bindings.triangle(Family.shape(C,row),parent,reference),
        LocalBinding.binding(C,C,Family.Code{root,Fn.Code{lookup}},LocalBank.roles(C,Family.Code{root,Fn.Code{lookup}}),c,row,same))):
  %sym_sym(Family.Row<C>,row,lookup(c),same) :
    TriSame(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
      Graph.compose(Arity.Triangle,Arity.TriangleEdge,Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        LocalBank.triangle_local(C,lookup,c,p_eq,r_eq),LocalBank.role_binding(C,root,lookup,c)),
      Graph.compose(Arity.Triangle,Arity.TriangleEdge,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        Bindings.triangle(Family.shape(C,row),parent,reference),
        LocalBinding.binding(C,C,Family.Code{root,Fn.Code{lookup}},LocalBank.roles(C,Family.Code{root,Fn.Code{lookup}}),c,row,_)))
  tri_eqs_fn(C,root,lookup,c,row,Equal.sym(Family.Row<C>,row,lookup(c),same))(p_eq,r_eq,parent,reference)

def key_eqs_fn(-C: Data, -root: C, -lookup: C -> Family.Row<C>, +c: C,
    -row: Family.Row<C>, rev: {lookup(c) == row : Family.Row<C>}) ->
    @+s_eq: Id.SetAt(C,Family.Code{root,Fn.Code{lookup}},c) ->
    @+p_eq: Id.ParentAt(C,Family.Code{root,Fn.Code{lookup}},c) ->
    @+set: Slots.Enabled(ShapeDeclarations.is_set(Reference.kind(C,Family.reference(C,row)))) ->
    @+parent: Slots.Enabled(Reference.present(C,Family.parent(C,row))) ->
    KeySame(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
      Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        LocalBank.key_local(C,lookup,c,s_eq,p_eq),LocalBank.role_binding(C,root,lookup,c)),
      Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        Bindings.key(Family.shape(C,row),parent,ShapeDeclarations.set_reference(Reference.kind(C,Family.reference(C,row)),set)),
        LocalBinding.binding(C,C,Family.Code{root,Fn.Code{lookup}},LocalBank.roles(C,Family.Code{root,Fn.Code{lookup}}),c,row,Equal.sym(Family.Row<C>,lookup(c),row,rev)))):
  %h@rev : @+s_eq: Id.SetAt(C,Family.Code{root,Fn.Code{lookup}},c) ->
    @+p_eq: Id.ParentAt(C,Family.Code{root,Fn.Code{lookup}},c) ->
    @+set: Slots.Enabled(ShapeDeclarations.is_set(Reference.kind(C,Family.reference(C,_)))) ->
    @+parent: Slots.Enabled(Reference.present(C,Family.parent(C,_))) ->
    KeySame(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
      Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        LocalBank.key_local(C,lookup,c,s_eq,p_eq),LocalBank.role_binding(C,root,lookup,c)),
      Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Recipe.Classes(Family.shape(C,_)),Recipe.Maps(Family.shape(C,_)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        Bindings.key(Family.shape(C,_),parent,ShapeDeclarations.set_reference(Reference.kind(C,Family.reference(C,_)),set)),
        LocalBinding.binding(C,C,Family.Code{root,Fn.Code{lookup}},LocalBank.roles(C,Family.Code{root,Fn.Code{lookup}}),c,_,Equal.sym(Family.Row<C>,lookup(c),_,h))))
  s_eq => p_eq => set => parent =>
    ({==},({==},({==},
      (Equal.cong(Slots.Enabled(Reference.present(C,Family.parent(C,lookup(c)))),Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
         u => Occurrence.Ordinary{c,Family.MapBox{Slots.ParentMap{u}}},Id.to_enabled(Reference.present(C,Family.parent(C,lookup(c))),p_eq),parent,
         enabled_unique(Reference.present(C,Family.parent(C,lookup(c))),p_eq,Id.to_enabled(Reference.present(C,Family.parent(C,lookup(c))),p_eq),parent)),
       Equal.cong(Slots.Enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(c))))),Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
         u => Occurrence.Ordinary{c,Family.MapBox{Slots.DereferenceMap{u}}},Id.set_reference(Reference.kind(C,Family.reference(C,lookup(c))),s_eq),ShapeDeclarations.set_reference(Reference.kind(C,Family.reference(C,lookup(c))),set),
         set_ref_unit(Reference.kind(C,Family.reference(C,lookup(c))),s_eq,set,Id.set_reference(Reference.kind(C,Family.reference(C,lookup(c))),s_eq)))))))

def key_eqs(-C: Data, -root: C, -lookup: C -> Family.Row<C>, +c: C,
    -row: Family.Row<C>, +same: {row == lookup(c) : Family.Row<C>},
    +s_eq: Id.SetAt(C,Family.Code{root,Fn.Code{lookup}},c),
    +p_eq: Id.ParentAt(C,Family.Code{root,Fn.Code{lookup}},c),
    +set: Slots.Enabled(ShapeDeclarations.is_set(Reference.kind(C,Family.reference(C,row)))),
    +parent: Slots.Enabled(Reference.present(C,Family.parent(C,row)))) ->
    KeySame(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
      Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        LocalBank.key_local(C,lookup,c,s_eq,p_eq),LocalBank.role_binding(C,root,lookup,c)),
      Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        Bindings.key(Family.shape(C,row),parent,ShapeDeclarations.set_reference(Reference.kind(C,Family.reference(C,row)),set)),
        LocalBinding.binding(C,C,Family.Code{root,Fn.Code{lookup}},LocalBank.roles(C,Family.Code{root,Fn.Code{lookup}}),c,row,same))):
  %sym_sym(Family.Row<C>,row,lookup(c),same) :
    KeySame(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
      Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        LocalBank.key_local(C,lookup,c,s_eq,p_eq),LocalBank.role_binding(C,root,lookup,c)),
      Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        Bindings.key(Family.shape(C,row),parent,ShapeDeclarations.set_reference(Reference.kind(C,Family.reference(C,row)),set)),
        LocalBinding.binding(C,C,Family.Code{root,Fn.Code{lookup}},LocalBank.roles(C,Family.Code{root,Fn.Code{lookup}}),c,row,_)))
  key_eqs_fn(C,root,lookup,c,row,Equal.sym(Family.Row<C>,row,lookup(c),same))(s_eq,p_eq,set,parent)

def cast_slot_range(-C: Data, +row: Family.Row<C>, -r2: Family.Row<C>, +eq: {row == r2 : Family.Row<C>}) ->
    @-e: Recipe.Maps(Family.shape(C,row)) ->
    {LocalBank.slot_range(C,r2,
       Slots.Enabled(Reference.present(C,Family.parent(C,r2))),
       Slots.Enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,r2)))),
       cast_map(C,row,r2,eq,e)) ==
     LocalBank.slot_range(C,row,
       Slots.Enabled(Reference.present(C,Family.parent(C,row))),
       Slots.Enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,row)))),e) : Builtin.Range}:
  %h@eq : @-e: Recipe.Maps(Family.shape(C,row)) ->
    {LocalBank.slot_range(C,_,
       Slots.Enabled(Reference.present(C,Family.parent(C,_))),
       Slots.Enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,_)))),
       cast_map(C,row,_,h,e)) ==
     LocalBank.slot_range(C,row,
       Slots.Enabled(Reference.present(C,Family.parent(C,row))),
       Slots.Enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,row)))),e) : Builtin.Range}
  e => {==}

def item_complete_at(-C: Data, +root: C, -lookup: C -> Family.Row<C>, +c: C, +row: Family.Row<C>,
    +same: {row == lookup(c) : Family.Row<C>},
    +item: ShapeDeclarations.Declaration<Family.shape(C,row)>) ->
    CompleteAt(C,Family.Code{root,Fn.Code{lookup}},c,Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,
      Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
      ShapeDeclarations.declaration(Family.shape(C,row),item),
      LocalBinding.binding(C,C,Family.Code{root,Fn.Code{lookup}},LocalBank.roles(C,Family.Code{root,Fn.Code{lookup}}),c,row,same))):
  match item:
        case ShapeDeclarations.OrdinaryDefault{edge,mode_eq}:
          +m_slot: Recipe.Maps(Family.shape(C,lookup(c))) = cast_map(C,row,lookup(c),same,edge)
          +o: Id.OrdinaryAt(C,Family.Code{root,Fn.Code{lookup}},c,Family.MapBox{m_slot}) =
            Equal.cong(Metadata.Mode,Bool,Id.is_ordinary,
              Realization.expected(Family.shape(C,lookup(c)),m_slot),Metadata.Ordinary{},
              Equal.trans(Metadata.Mode,Realization.expected(Family.shape(C,lookup(c)),m_slot),Realization.expected(Family.shape(C,row),edge),Metadata.Ordinary{},
                cast_map_mode(C,row,lookup(c),same)(edge),mode_eq))
          +b1: Graph.Code<Arity.Unary,Unit,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>> =
            Arrow.set_valued(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,Builtins.code(),LocalBank.role_graph(C,root,lookup),Occurrence.Ordinary{c,Family.MapBox{m_slot}})
          +b2: Graph.Code<Arity.Unary,Unit,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>> =
            Graph.compose(Arity.Unary,Unit,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
              Arrow.set_valued(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),Builtins.code(),Recipe.graph(Family.shape(C,row)),edge),LocalBinding.binding(C,C,Family.Code{root,Fn.Code{lookup}},LocalBank.roles(C,Family.Code{root,Fn.Code{lookup}}),c,row,same))
          (Id.SetValued{c,Family.MapBox{m_slot},o},(Formula.Formula{Builtin.SetValued{},b1},
            ({==},({==},({==},unary_same(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,b1,b2,set_eqs(C,root,lookup,c,row,same,edge)))))))
        case ShapeDeclarations.HeadMultiplicity{parent}:
          +m_slot: Recipe.Maps(Family.shape(C,lookup(c))) = cast_map(C,row,lookup(c),same,Slots.HeadMap{parent})
          +b1: Graph.Code<Arity.Unary,Unit,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>> =
            Arrow.binding(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.role_graph(C,root,lookup),Occurrence.Ordinary{c,Family.MapBox{m_slot}})
          +b2: Graph.Code<Arity.Unary,Unit,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>> =
            Graph.compose(Arity.Unary,Unit,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
              Arrow.binding(Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),Recipe.graph(Family.shape(C,row)),Slots.HeadMap{parent}),LocalBinding.binding(C,C,Family.Code{root,Fn.Code{lookup}},LocalBank.roles(C,Family.Code{root,Fn.Code{lookup}}),c,row,same))
          (Id.Multiplicity{c,Family.MapBox{m_slot}},(Formula.Formula{Builtin.TargetMultiplicity{Family.multiplicity(C,row)},b1},
            ({==},(Equal.cong(Builtin.Range,Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>>,
                     r => Formula.Formula{Builtin.TargetMultiplicity{r},b1},Family.multiplicity(C,row),LocalBank.map_range(C,lookup,c,Family.MapBox{m_slot}),
                     Equal.sym(Builtin.Range,LocalBank.map_range(C,lookup,c,Family.MapBox{m_slot}),Family.multiplicity(C,row),cast_slot_range(C,row,lookup(c),same)(Slots.HeadMap{parent}))),
                   ({==},unary_same(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,b1,b2,mult_eqs(C,root,lookup,c,row,same,Slots.HeadMap{parent})))))))
        case ShapeDeclarations.TargetMultiplicity{parent,reference}:
          +m_slot: Recipe.Maps(Family.shape(C,lookup(c))) = cast_map(C,row,lookup(c),same,Slots.TargetMap{parent,reference})
          +b1: Graph.Code<Arity.Unary,Unit,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>> =
            Arrow.binding(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.role_graph(C,root,lookup),Occurrence.Ordinary{c,Family.MapBox{m_slot}})
          +b2: Graph.Code<Arity.Unary,Unit,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>> =
            Graph.compose(Arity.Unary,Unit,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
              Arrow.binding(Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),Recipe.graph(Family.shape(C,row)),Slots.TargetMap{parent,reference}),LocalBinding.binding(C,C,Family.Code{root,Fn.Code{lookup}},LocalBank.roles(C,Family.Code{root,Fn.Code{lookup}}),c,row,same))
          (Id.Multiplicity{c,Family.MapBox{m_slot}},(Formula.Formula{Builtin.TargetMultiplicity{Family.multiplicity(C,row)},b1},
            ({==},(Equal.cong(Builtin.Range,Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>>,
                     r => Formula.Formula{Builtin.TargetMultiplicity{r},b1},Family.multiplicity(C,row),LocalBank.map_range(C,lookup,c,Family.MapBox{m_slot}),
                     Equal.sym(Builtin.Range,LocalBank.map_range(C,lookup,c,Family.MapBox{m_slot}),Family.multiplicity(C,row),cast_slot_range(C,row,lookup(c),same)(Slots.TargetMap{parent,reference}))),
                   ({==},unary_same(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,b1,b2,mult_eqs(C,root,lookup,c,row,same,Slots.TargetMap{parent,reference})))))))
        case ShapeDeclarations.ParentMultiplicity{parent}:
          +m_slot: Recipe.Maps(Family.shape(C,lookup(c))) = cast_map(C,row,lookup(c),same,Slots.ParentMap{parent})
          +b1: Graph.Code<Arity.Unary,Unit,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>> =
            Arrow.binding(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.role_graph(C,root,lookup),Occurrence.Ordinary{c,Family.MapBox{m_slot}})
          +b2: Graph.Code<Arity.Unary,Unit,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>> =
            Graph.compose(Arity.Unary,Unit,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
              Arrow.binding(Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),Recipe.graph(Family.shape(C,row)),Slots.ParentMap{parent}),LocalBinding.binding(C,C,Family.Code{root,Fn.Code{lookup}},LocalBank.roles(C,Family.Code{root,Fn.Code{lookup}}),c,row,same))
          (Id.Multiplicity{c,Family.MapBox{m_slot}},(Formula.Formula{Builtin.TargetMultiplicity{Defaults.one()},b1},
            ({==},(Equal.cong(Builtin.Range,Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>>,
                     r => Formula.Formula{Builtin.TargetMultiplicity{r},b1},Defaults.one(),LocalBank.map_range(C,lookup,c,Family.MapBox{m_slot}),
                     Equal.sym(Builtin.Range,LocalBank.map_range(C,lookup,c,Family.MapBox{m_slot}),Defaults.one(),cast_slot_range(C,row,lookup(c),same)(Slots.ParentMap{parent}))),
                   ({==},unary_same(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,b1,b2,mult_eqs(C,root,lookup,c,row,same,Slots.ParentMap{parent})))))))
        case ShapeDeclarations.DereferenceMultiplicity{reference}:
          +m_slot: Recipe.Maps(Family.shape(C,lookup(c))) = cast_map(C,row,lookup(c),same,Slots.DereferenceMap{reference})
          +b1: Graph.Code<Arity.Unary,Unit,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>> =
            Arrow.binding(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.role_graph(C,root,lookup),Occurrence.Ordinary{c,Family.MapBox{m_slot}})
          +b2: Graph.Code<Arity.Unary,Unit,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>> =
            Graph.compose(Arity.Unary,Unit,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
              Arrow.binding(Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),Recipe.graph(Family.shape(C,row)),Slots.DereferenceMap{reference}),LocalBinding.binding(C,C,Family.Code{root,Fn.Code{lookup}},LocalBank.roles(C,Family.Code{root,Fn.Code{lookup}}),c,row,same))
          (Id.Multiplicity{c,Family.MapBox{m_slot}},(Formula.Formula{Builtin.TargetMultiplicity{Defaults.one()},b1},
            ({==},(Equal.cong(Builtin.Range,Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>>,
                     r => Formula.Formula{Builtin.TargetMultiplicity{r},b1},Defaults.one(),LocalBank.map_range(C,lookup,c,Family.MapBox{m_slot}),
                     Equal.sym(Builtin.Range,LocalBank.map_range(C,lookup,c,Family.MapBox{m_slot}),Defaults.one(),cast_slot_range(C,row,lookup(c),same)(Slots.DereferenceMap{reference}))),
                   ({==},unary_same(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,b1,b2,mult_eqs(C,root,lookup,c,row,same,Slots.DereferenceMap{reference})))))))
        case ShapeDeclarations.Inverse{parent}:
          +p_eq: Id.ParentAt(C,Family.Code{root,Fn.Code{lookup}},c) =
            Equal.trans(Bool,Reference.present(C,Family.parent(C,lookup(c))),Reference.present(C,Family.parent(C,row)),True{},
              Equal.cong(Family.Row<C>,Bool,r => Reference.present(C,Family.parent(C,r)),lookup(c),row,Equal.sym(Family.Row<C>,row,lookup(c),same)),
              Id.from_enabled(Reference.present(C,Family.parent(C,row)),parent))
          +b1: Graph.Code<Arity.Opposite,Bool,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>> =
            Graph.compose(Arity.Opposite,Bool,Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
              LocalBank.inverse_local(C,lookup,c,p_eq),LocalBank.role_binding(C,root,lookup,c))
          +b2: Graph.Code<Arity.Opposite,Bool,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>> =
            Graph.compose(Arity.Opposite,Bool,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
              Bindings.inverse(Family.shape(C,row),parent),LocalBinding.binding(C,C,Family.Code{root,Fn.Code{lookup}},LocalBank.roles(C,Family.Code{root,Fn.Code{lookup}}),c,row,same))
          (Id.Inverse{c,p_eq},(Formula.Formula{Builtin.Inverse{},b1},
            ({==},({==},({==},opp_same(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,b1,b2,opp_eqs(C,root,lookup,c,row,same,p_eq,parent)))))))
        case ShapeDeclarations.Triangle{parent,reference}:
          +p_eq: Id.ParentAt(C,Family.Code{root,Fn.Code{lookup}},c) =
            Equal.trans(Bool,Reference.present(C,Family.parent(C,lookup(c))),Reference.present(C,Family.parent(C,row)),True{},
              Equal.cong(Family.Row<C>,Bool,r => Reference.present(C,Family.parent(C,r)),lookup(c),row,Equal.sym(Family.Row<C>,row,lookup(c),same)),
              Id.from_enabled(Reference.present(C,Family.parent(C,row)),parent))
          +r_eq: Id.ReferenceAt(C,Family.Code{root,Fn.Code{lookup}},c) =
            Equal.trans(Bool,ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(c)))),ShapeRoles.reference(Reference.kind(C,Family.reference(C,row))),True{},
              Equal.cong(Family.Row<C>,Bool,r => ShapeRoles.reference(Reference.kind(C,Family.reference(C,r))),lookup(c),row,Equal.sym(Family.Row<C>,row,lookup(c),same)),
              Id.from_enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,row))),reference))
          +b1: Graph.Code<Arity.Triangle,Arity.TriangleEdge,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>> =
            Graph.compose(Arity.Triangle,Arity.TriangleEdge,Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
              LocalBank.triangle_local(C,lookup,c,p_eq,r_eq),LocalBank.role_binding(C,root,lookup,c))
          +b2: Graph.Code<Arity.Triangle,Arity.TriangleEdge,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>> =
            Graph.compose(Arity.Triangle,Arity.TriangleEdge,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
              Bindings.triangle(Family.shape(C,row),parent,reference),LocalBinding.binding(C,C,Family.Code{root,Fn.Code{lookup}},LocalBank.roles(C,Family.Code{root,Fn.Code{lookup}}),c,row,same))
          (Id.Commutation{c,p_eq,r_eq},(Formula.Formula{Builtin.Commutation{},b1},
            ({==},({==},({==},tri_same(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,b1,b2,tri_eqs(C,root,lookup,c,row,same,p_eq,r_eq,parent,reference)))))))
        case ShapeDeclarations.LiteralKey{set,parent}:
          +p_eq: Id.ParentAt(C,Family.Code{root,Fn.Code{lookup}},c) =
            Equal.trans(Bool,Reference.present(C,Family.parent(C,lookup(c))),Reference.present(C,Family.parent(C,row)),True{},
              Equal.cong(Family.Row<C>,Bool,r => Reference.present(C,Family.parent(C,r)),lookup(c),row,Equal.sym(Family.Row<C>,row,lookup(c),same)),
              Id.from_enabled(Reference.present(C,Family.parent(C,row)),parent))
          +s_eq: Id.SetAt(C,Family.Code{root,Fn.Code{lookup}},c) =
            Equal.trans(Syntax.DeclKind,Reference.kind(C,Family.reference(C,lookup(c))),Reference.kind(C,Family.reference(C,row)),Syntax.ReferenceSet{},
              Equal.cong(Family.Row<C>,Syntax.DeclKind,r => Reference.kind(C,Family.reference(C,r)),lookup(c),row,Equal.sym(Family.Row<C>,row,lookup(c),same)),
              ShapeDeclarations.set_kind(Reference.kind(C,Family.reference(C,row)),set))
          +b1: Graph.Code<Arity.Fan<Index.At(2n)>,Index.At(2n),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>> =
            Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
              LocalBank.key_local(C,lookup,c,s_eq,p_eq),LocalBank.role_binding(C,root,lookup,c))
          +b2: Graph.Code<Arity.Fan<Index.At(2n)>,Index.At(2n),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>> =
            Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
              Bindings.key(Family.shape(C,row),parent,ShapeDeclarations.set_reference(Reference.kind(C,Family.reference(C,row)),set)),LocalBinding.binding(C,C,Family.Code{root,Fn.Code{lookup}},LocalBank.roles(C,Family.Code{root,Fn.Code{lookup}}),c,row,same))
          (Id.LiteralKey{c,s_eq,p_eq},(Formula.Formula{Builtin.KeyFamily{2n},b1},
            ({==},({==},({==},key_same(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,b1,b2,key_eqs(C,root,lookup,c,row,same,s_eq,p_eq,set,parent)))))))

def item_complete(-C: Data, +family: Family.Code<C>, +c: C, +row: Family.Row<C>,
    +same: LocalBinding.RowAt(C,family,c,row),
    +item: ShapeDeclarations.Declaration<Family.shape(C,row)>) ->
    CompleteAt(C,family,c,Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,
      Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,family>,
      ShapeDeclarations.declaration(Family.shape(C,row),item),
      LocalBinding.binding(C,C,family,LocalBank.roles(C,family),c,row,same))):
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      item_complete_at(C,root,lookup,c,row,same,item)

def translate_path(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, -W: Data, -F: Data,
    -p: S, -q: S, +e: {p == q : S}, +b: Graph.Code<A(p),R(p),V,E>, +map: Graph.Code<V,E,W,F>) ->
    @+c: Graph.Code<A(q),R(q),V,E> -> Graph.Same(A(q),R(q),V,E,Formula.cast(S,A,R,V,E,p,q,e,b),c) ->
      Formula.Same(S,A,R,W,F,Formula.Formula{p,Graph.compose(A(p),R(p),V,E,W,F,b,map)},Formula.Formula{q,Graph.compose(A(q),R(q),V,E,W,F,c,map)}):
  %h@e : @+c: Graph.Code<A(_),R(_),V,E> -> Graph.Same(A(_),R(_),V,E,Formula.cast(S,A,R,V,E,p,_,h,b),c) ->
    Formula.Same(S,A,R,W,F,Formula.Formula{p,Graph.compose(A(p),R(p),V,E,W,F,b,map)},Formula.Formula{_,Graph.compose(A(_),R(_),V,E,W,F,c,map)})
  c => same => ({==},Graph.post_cong(A(p),R(p),V,E,W,F,b,c,map,same))

def translate_cong(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, -W: Data, -F: Data,
    +f: Formula.Code<S,A,R,V,E>, +g: Formula.Code<S,A,R,V,E>, +map: Graph.Code<V,E,W,F>,
    same: Formula.Same(S,A,R,V,E,f,g)) ->
    Formula.Same(S,A,R,W,F,Formula.translate(S,A,R,V,E,W,F,f,map),Formula.translate(S,A,R,V,E,W,F,g,map)):
  match f g:
    case Formula.Formula{p,b} Formula.Formula{q,c}:
      match same:
        case (e,maps): translate_path(S,A,R,V,E,W,F,p,q,e,b,map)(c,maps)

def extend_complete(-C: Data, +family: Family.Code<C>, +c: C,
    +mid: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,family>>,
    +target: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,family>>,
    base: CompleteAt(C,family,c,mid),
    tail: Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,family>,mid,target)) ->
    CompleteAt(C,family,c,target):
  match base:
    case (id,(f,(owner_eq,(f_at,f_same)))):
      +f: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,family>> = f
      (id,(f,(owner_eq,(f_at,FormulaEquality.trans(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,family>,f,mid,target,f_same,tail)))))

# [proof->req~clafer-compile-formulas~1]
def local_complete(-C: Data, +family: Family.Code<C>, +c: C, +row: Family.Row<C>,
    +same: LocalBinding.RowAt(C,family,c,row),
    +original: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row))>,
    member: ShapeDeclarations.Entry<Family.shape(C,row),original>) ->
    CompleteAt(C,family,c,Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,
      Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,family>,
      original,LocalBinding.binding(C,C,family,LocalBank.roles(C,family),c,row,same))):
  match member:
    case ShapeDeclarations.Member{item,item_same}:
      +item: ShapeDeclarations.Declaration<Family.shape(C,row)> = item
      +bind: Graph.Code<Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,family>> =
        LocalBinding.binding(C,C,family,LocalBank.roles(C,family),c,row,same)
      extend_complete(C,family,c,
        Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,family>,
          ShapeDeclarations.declaration(Family.shape(C,row),item),bind),
        Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,family>,
          original,bind),
        item_complete(C,family,c,row,same,item),
        translate_cong(Builtin.Symbol,Arity.vertices,Arity.edges,
          Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,family>,
          ShapeDeclarations.declaration(Family.shape(C,row),item),original,bind,item_same))

def cast_map_back(-C: Data, -r1: Family.Row<C>, -r2: Family.Row<C>, +eq: {r1 == r2 : Family.Row<C>}) ->
    @-s: Recipe.Maps(Family.shape(C,r2)) ->
    {cast_map(C,r1,r2,eq,cast_map(C,r2,r1,Equal.sym(Family.Row<C>,r1,r2,eq),s)) == s : Recipe.Maps(Family.shape(C,r2))}:
  %h@eq : @-s: Recipe.Maps(Family.shape(C,_)) ->
    {cast_map(C,r1,_,h,cast_map(C,_,r1,Equal.sym(Family.Row<C>,r1,_,h),s)) == s : Recipe.Maps(Family.shape(C,_))}
  s => {==}

def mult_item(-C: Data, -row: Family.Row<C>,
    slot: Slots.MapSlots<Slots.Enabled(Reference.present(C,Family.parent(C,row))),Slots.Enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,row))))>) ->
    ShapeDeclarations.Declaration<Family.shape(C,row)>:
  match slot:
    case Slots.HeadMap{p}: ShapeDeclarations.HeadMultiplicity{p}
    case Slots.TargetMap{p,r}: ShapeDeclarations.TargetMultiplicity{p,r}
    case Slots.ParentMap{p}: ShapeDeclarations.ParentMultiplicity{p}
    case Slots.DereferenceMap{r}: ShapeDeclarations.DereferenceMultiplicity{r}

def mult_item_eq(-C: Data, +row: Family.Row<C>,
    +edge: Recipe.Maps(Family.shape(C,row))) ->
    {ShapeDeclarations.declaration(Family.shape(C,row),mult_item(C,row,edge)) ==
     Formula.Formula{Builtin.TargetMultiplicity{LocalBank.slot_range(C,row,
       Slots.Enabled(Reference.present(C,Family.parent(C,row))),
       Slots.Enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,row)))),edge)},
       Arrow.binding(Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),Recipe.graph(Family.shape(C,row)),edge)} :
     Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row))>}:
  match edge:
    case Slots.HeadMap{p}: {==}
    case Slots.TargetMap{p,r}: {==}
    case Slots.ParentMap{p}: {==}
    case Slots.DereferenceMap{r}: {==}

def classify_at(-C: Data, +root: C, -lookup: C -> Family.Row<C>,
    +id: Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>, +row: Family.Row<C>,
    +same: {row == lookup(Id.owner(C,Family.Code{root,Fn.Code{lookup}},id)) : Family.Row<C>}) ->
    Origin<C,Family.Code{root,Fn.Code{lookup}},id,row,same>:
  match id:
    case Id.Inclusion{c,slot}:
      SuperInclusion{c,slot,{==}}
    case Id.SetValued{c,Family.MapBox{slot},ordinary}:
      +edge: Recipe.Maps(Family.shape(C,row)) = cast_map(C,lookup(c),row,Equal.sym(Family.Row<C>,row,lookup(c),same),slot)
      +back: {cast_map(C,row,lookup(c),same,edge) == slot : Recipe.Maps(Family.shape(C,lookup(c)))} =
        cast_map_back(C,row,lookup(c),same)(slot)
      +is_ord_row: {Id.is_ordinary(Realization.expected(Family.shape(C,row),edge)) == True{} : Bool} =
        Equal.trans(Bool,Id.is_ordinary(Realization.expected(Family.shape(C,row),edge)),
          Id.is_ordinary(Realization.expected(Family.shape(C,lookup(c)),slot)),True{},
          Equal.cong(Metadata.Mode,Bool,Id.is_ordinary,Realization.expected(Family.shape(C,row),edge),Realization.expected(Family.shape(C,lookup(c)),slot),
            Equal.trans(Metadata.Mode,Realization.expected(Family.shape(C,row),edge),
              Realization.expected(Family.shape(C,lookup(c)),cast_map(C,row,lookup(c),same,edge)),
              Realization.expected(Family.shape(C,lookup(c)),slot),
              Equal.sym(Metadata.Mode,Realization.expected(Family.shape(C,lookup(c)),cast_map(C,row,lookup(c),same,edge)),Realization.expected(Family.shape(C,row),edge),
                cast_map_mode(C,row,lookup(c),same)(edge)),
              Equal.cong(Recipe.Maps(Family.shape(C,lookup(c))),Metadata.Mode,s => Realization.expected(Family.shape(C,lookup(c)),s),cast_map(C,row,lookup(c),same,edge),slot,back))),
          ordinary)
      +item: ShapeDeclarations.Declaration<Family.shape(C,row)> =
        ShapeDeclarations.OrdinaryDefault{edge,mode_ordinary(Realization.expected(Family.shape(C,row),edge),is_ord_row)}
      +orig: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row))> =
        ShapeDeclarations.declaration(Family.shape(C,row),item)
      +bind: Graph.Code<Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>> =
        LocalBinding.binding(C,C,Family.Code{root,Fn.Code{lookup}},LocalBank.roles(C,Family.Code{root,Fn.Code{lookup}}),c,row,same)
      +b_cast: Graph.Code<Arity.Unary,Unit,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>> =
        Arrow.set_valued(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,Builtins.code(),LocalBank.role_graph(C,root,lookup),Occurrence.Ordinary{c,Family.MapBox{cast_map(C,row,lookup(c),same,edge)}})
      +b_slot: Graph.Code<Arity.Unary,Unit,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>> =
        Arrow.set_valued(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,Builtins.code(),LocalBank.role_graph(C,root,lookup),Occurrence.Ordinary{c,Family.MapBox{slot}})
      +b2: Graph.Code<Arity.Unary,Unit,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>> =
        Graph.compose(Arity.Unary,Unit,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
          Arrow.set_valued(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),Builtins.code(),Recipe.graph(Family.shape(C,row)),edge),bind)
      +cast_eq_slot: {Formula.Formula{Builtin.SetValued{},b_cast} == Formula.Formula{Builtin.SetValued{},b_slot} : Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>>} =
        Equal.cong(Recipe.Maps(Family.shape(C,lookup(c))),Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>>,
          s => Formula.Formula{Builtin.SetValued{},Arrow.set_valued(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,Builtins.code(),LocalBank.role_graph(C,root,lookup),Occurrence.Ordinary{c,Family.MapBox{s}})},
          cast_map(C,row,lookup(c),same,edge),slot,back)
      LocalShape{LocalDeclarations.Entry{orig,ShapeDeclarations.indexed(Family.shape(C,row),item),
        (%cast_eq_slot : Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,orig,bind),_);
         FormulaEquality.sym(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
           Formula.Formula{Builtin.SetValued{},b_cast},Formula.Formula{Builtin.SetValued{},b2},
           ({==},unary_same(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,b_cast,b2,set_eqs(C,root,lookup,c,row,same,edge)))))}}
    case Id.Multiplicity{c,Family.MapBox{slot}}:
      +edge: Recipe.Maps(Family.shape(C,row)) = cast_map(C,lookup(c),row,Equal.sym(Family.Row<C>,row,lookup(c),same),slot)
      +back: {cast_map(C,row,lookup(c),same,edge) == slot : Recipe.Maps(Family.shape(C,lookup(c)))} =
        cast_map_back(C,row,lookup(c),same)(slot)
      +item: ShapeDeclarations.Declaration<Family.shape(C,row)> = mult_item(C,row,edge)
      +orig: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row))> =
        ShapeDeclarations.declaration(Family.shape(C,row),item)
      +bind: Graph.Code<Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>> =
        LocalBinding.binding(C,C,Family.Code{root,Fn.Code{lookup}},LocalBank.roles(C,Family.Code{root,Fn.Code{lookup}}),c,row,same)
      +rng_row: Builtin.Range = LocalBank.slot_range(C,row,
        Slots.Enabled(Reference.present(C,Family.parent(C,row))),
        Slots.Enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,row)))),edge)
      +rng_slot: Builtin.Range = LocalBank.slot_range(C,row,
        Slots.Enabled(Reference.present(C,Family.parent(C,lookup(c)))),
        Slots.Enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(c))))),slot)
      +b_cast: Graph.Code<Arity.Unary,Unit,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>> =
        Arrow.binding(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.role_graph(C,root,lookup),Occurrence.Ordinary{c,Family.MapBox{cast_map(C,row,lookup(c),same,edge)}})
      +b_slot: Graph.Code<Arity.Unary,Unit,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>> =
        Arrow.binding(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.role_graph(C,root,lookup),Occurrence.Ordinary{c,Family.MapBox{slot}})
      +b2: Graph.Code<Arity.Unary,Unit,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>> =
        Graph.compose(Arity.Unary,Unit,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
          Arrow.binding(Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),Recipe.graph(Family.shape(C,row)),edge),bind)
      +rng_eq: {rng_row == rng_slot : Builtin.Range} =
        Equal.trans(Builtin.Range,rng_row,
          LocalBank.slot_range(C,row,Slots.Enabled(Reference.present(C,Family.parent(C,lookup(c)))),Slots.Enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(c))))),cast_map(C,row,lookup(c),same,edge)),
          rng_slot,
          (%h@same : {LocalBank.slot_range(C,row,Slots.Enabled(Reference.present(C,Family.parent(C,row))),Slots.Enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,row)))),edge) ==
                      LocalBank.slot_range(C,row,Slots.Enabled(Reference.present(C,Family.parent(C,_))),Slots.Enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,_)))),cast_map(C,row,_,h,edge)) : Builtin.Range}; {==}),
          Equal.cong(Recipe.Maps(Family.shape(C,lookup(c))),Builtin.Range,
            s => LocalBank.slot_range(C,row,Slots.Enabled(Reference.present(C,Family.parent(C,lookup(c)))),Slots.Enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(c))))),s),
            cast_map(C,row,lookup(c),same,edge),slot,back))
      +target_eq: {Formula.Formula{Builtin.TargetMultiplicity{rng_row},b_cast} == Formula.Formula{Builtin.TargetMultiplicity{rng_slot},b_slot} :
                   Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>>} =
        Equal.trans(Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>>,
          Formula.Formula{Builtin.TargetMultiplicity{rng_row},b_cast},
          Formula.Formula{Builtin.TargetMultiplicity{rng_slot},b_cast},
          Formula.Formula{Builtin.TargetMultiplicity{rng_slot},b_slot},
          Equal.cong(Builtin.Range,Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>>,
            r => Formula.Formula{Builtin.TargetMultiplicity{r},b_cast},rng_row,rng_slot,rng_eq),
          Equal.cong(Recipe.Maps(Family.shape(C,lookup(c))),Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>>,
            s => Formula.Formula{Builtin.TargetMultiplicity{rng_slot},Arrow.binding(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.role_graph(C,root,lookup),Occurrence.Ordinary{c,Family.MapBox{s}})},
            cast_map(C,row,lookup(c),same,edge),slot,back))
      +trans_orig_eq: {Formula.Formula{Builtin.TargetMultiplicity{rng_row},b2} == Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,orig,bind) :
                       Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>>} =
        Equal.sym(Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>>,
          Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,orig,bind),
          Formula.Formula{Builtin.TargetMultiplicity{rng_row},b2},
          Equal.cong(Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row))>,
            Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>>,
            x => Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,x,bind),
            orig,Formula.Formula{Builtin.TargetMultiplicity{rng_row},Arrow.binding(Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),Recipe.graph(Family.shape(C,row)),edge)},
            mult_item_eq(C,row,edge)))
      LocalShape{LocalDeclarations.Entry{orig,ShapeDeclarations.indexed(Family.shape(C,row),item),
        (%trans_orig_eq : Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,_,Formula.Formula{Builtin.TargetMultiplicity{rng_slot},b_slot});
         %target_eq : Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,Formula.Formula{Builtin.TargetMultiplicity{rng_row},b2},_);
         FormulaEquality.sym(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
           Formula.Formula{Builtin.TargetMultiplicity{rng_row},b_cast},Formula.Formula{Builtin.TargetMultiplicity{rng_row},b2},
           ({==},unary_same(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,b_cast,b2,mult_eqs(C,root,lookup,c,row,same,edge)))))}}
    case Id.Inverse{c,p_eq}:
      +parent: Slots.Enabled(Reference.present(C,Family.parent(C,row))) =
        Id.to_enabled(Reference.present(C,Family.parent(C,row)),
          Equal.trans(Bool,Reference.present(C,Family.parent(C,row)),Reference.present(C,Family.parent(C,lookup(c))),True{},
            Equal.cong(Family.Row<C>,Bool,r => Reference.present(C,Family.parent(C,r)),row,lookup(c),same),p_eq))
      +item: ShapeDeclarations.Declaration<Family.shape(C,row)> = ShapeDeclarations.Inverse{parent}
      +orig: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row))> =
        ShapeDeclarations.declaration(Family.shape(C,row),item)
      +bind: Graph.Code<Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>> =
        LocalBinding.binding(C,C,Family.Code{root,Fn.Code{lookup}},LocalBank.roles(C,Family.Code{root,Fn.Code{lookup}}),c,row,same)
      +b1: Graph.Code<Arity.Opposite,Bool,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>> =
        Graph.compose(Arity.Opposite,Bool,Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
          LocalBank.inverse_local(C,lookup,c,p_eq),LocalBank.role_binding(C,root,lookup,c))
      +b2: Graph.Code<Arity.Opposite,Bool,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>> =
        Graph.compose(Arity.Opposite,Bool,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
          Bindings.inverse(Family.shape(C,row),parent),bind)
      LocalShape{LocalDeclarations.Entry{orig,ShapeDeclarations.indexed(Family.shape(C,row),item),
        FormulaEquality.sym(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
          Formula.Formula{Builtin.Inverse{},b1},Formula.Formula{Builtin.Inverse{},b2},
          ({==},opp_same(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,b1,b2,opp_eqs(C,root,lookup,c,row,same,p_eq,parent))))}}
    case Id.Commutation{c,p_eq,r_eq}:
      +parent: Slots.Enabled(Reference.present(C,Family.parent(C,row))) =
        Id.to_enabled(Reference.present(C,Family.parent(C,row)),
          Equal.trans(Bool,Reference.present(C,Family.parent(C,row)),Reference.present(C,Family.parent(C,lookup(c))),True{},
            Equal.cong(Family.Row<C>,Bool,r => Reference.present(C,Family.parent(C,r)),row,lookup(c),same),p_eq))
      +reference: Slots.Enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,row)))) =
        Id.to_enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,row))),
          Equal.trans(Bool,ShapeRoles.reference(Reference.kind(C,Family.reference(C,row))),ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(c)))),True{},
            Equal.cong(Family.Row<C>,Bool,r => ShapeRoles.reference(Reference.kind(C,Family.reference(C,r))),row,lookup(c),same),r_eq))
      +item: ShapeDeclarations.Declaration<Family.shape(C,row)> = ShapeDeclarations.Triangle{parent,reference}
      +orig: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row))> =
        ShapeDeclarations.declaration(Family.shape(C,row),item)
      +bind: Graph.Code<Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>> =
        LocalBinding.binding(C,C,Family.Code{root,Fn.Code{lookup}},LocalBank.roles(C,Family.Code{root,Fn.Code{lookup}}),c,row,same)
      +b1: Graph.Code<Arity.Triangle,Arity.TriangleEdge,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>> =
        Graph.compose(Arity.Triangle,Arity.TriangleEdge,Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
          LocalBank.triangle_local(C,lookup,c,p_eq,r_eq),LocalBank.role_binding(C,root,lookup,c))
      +b2: Graph.Code<Arity.Triangle,Arity.TriangleEdge,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>> =
        Graph.compose(Arity.Triangle,Arity.TriangleEdge,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
          Bindings.triangle(Family.shape(C,row),parent,reference),bind)
      LocalShape{LocalDeclarations.Entry{orig,ShapeDeclarations.indexed(Family.shape(C,row),item),
        FormulaEquality.sym(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
          Formula.Formula{Builtin.Commutation{},b1},Formula.Formula{Builtin.Commutation{},b2},
          ({==},tri_same(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,b1,b2,tri_eqs(C,root,lookup,c,row,same,p_eq,r_eq,parent,reference))))}}
    case Id.LiteralKey{c,s_eq,p_eq}:
      +parent: Slots.Enabled(Reference.present(C,Family.parent(C,row))) =
        Id.to_enabled(Reference.present(C,Family.parent(C,row)),
          Equal.trans(Bool,Reference.present(C,Family.parent(C,row)),Reference.present(C,Family.parent(C,lookup(c))),True{},
            Equal.cong(Family.Row<C>,Bool,r => Reference.present(C,Family.parent(C,r)),row,lookup(c),same),p_eq))
      +set: Slots.Enabled(ShapeDeclarations.is_set(Reference.kind(C,Family.reference(C,row)))) =
        Id.set_slot(Reference.kind(C,Family.reference(C,row)),
          Equal.trans(Syntax.DeclKind,Reference.kind(C,Family.reference(C,row)),Reference.kind(C,Family.reference(C,lookup(c))),Syntax.ReferenceSet{},
            Equal.cong(Family.Row<C>,Syntax.DeclKind,r => Reference.kind(C,Family.reference(C,r)),row,lookup(c),same),s_eq))
      +item: ShapeDeclarations.Declaration<Family.shape(C,row)> = ShapeDeclarations.LiteralKey{set,parent}
      +orig: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row))> =
        ShapeDeclarations.declaration(Family.shape(C,row),item)
      +bind: Graph.Code<Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>> =
        LocalBinding.binding(C,C,Family.Code{root,Fn.Code{lookup}},LocalBank.roles(C,Family.Code{root,Fn.Code{lookup}}),c,row,same)
      +b1: Graph.Code<Arity.Fan<Index.At(2n)>,Index.At(2n),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>> =
        Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
          LocalBank.key_local(C,lookup,c,s_eq,p_eq),LocalBank.role_binding(C,root,lookup,c))
      +b2: Graph.Code<Arity.Fan<Index.At(2n)>,Index.At(2n),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>> =
        Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
          Bindings.key(Family.shape(C,row),parent,ShapeDeclarations.set_reference(Reference.kind(C,Family.reference(C,row)),set)),bind)
      LocalShape{LocalDeclarations.Entry{orig,ShapeDeclarations.indexed(Family.shape(C,row),item),
        FormulaEquality.sym(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
          Formula.Formula{Builtin.KeyFamily{2n},b1},Formula.Formula{Builtin.KeyFamily{2n},b2},
          ({==},key_same(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,b1,b2,key_eqs(C,root,lookup,c,row,same,s_eq,p_eq,set,parent))))}}

# [proof->req~clafer-compile-formulas~1]
def classify(-C: Data, +family: Family.Code<C>, +id: Id.LocalId<C,family>, +row: Family.Row<C>,
    +same: LocalBinding.RowAt(C,family,Id.owner(C,family,id),row)) ->
    Origin<C,family,id,row,same>:
  match family:
    case Family.Code{root,Fn.Code{lookup}}: classify_at(C,root,lookup,id,row,same)
