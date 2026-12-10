import Base
import ./BindingFixture.bend as Binding
import ../shape/Recipe.bend as Recipe
import ../shape/Slots.bend as Slots
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph

# Full-formula observations retain the actual symbol path by equality induction.
# They require neither proof irrelevance nor equality of raw function codes.
def is_target(-recipe: Recipe.Code,edge: Recipe.Maps(recipe)) -> Bool:
  match edge:
    case Slots.HeadMap{p}: False{}
    case Slots.ParentMap{p}: False{}
    case Slots.DereferenceMap{r}: False{}
    case Slots.TargetMap{p,r}: True{}

def is_deref(-recipe: Recipe.Code,edge: Recipe.Maps(recipe)) -> Bool:
  match edge:
    case Slots.HeadMap{p}: False{}
    case Slots.ParentMap{p}: False{}
    case Slots.DereferenceMap{r}: True{}
    case Slots.TargetMap{p,r}: False{}

def set_target(+recipe: Recipe.Code,p: Builtin.Symbol,b: Graph.Code<Arity.vertices(p),Arity.edges(p),Recipe.Classes(recipe),Recipe.Maps(recipe)>) -> Fn.Code<Unit,Bool>:
  match p:
    case Builtin.Inverse{}: Fn.Code{x => False{}}
    case Builtin.Commutation{}: Fn.Code{x => False{}}
    case Builtin.KeyFamily{n}: Fn.Code{x => False{}}
    case Builtin.Cover{n}: Fn.Code{x => False{}}
    case Builtin.Disjoint{n}: Fn.Code{x => False{}}
    case Builtin.SetValued{}:
      match b:
        case Graph.Code{v,Fn.Code{e}}: Fn.Code{x => is_target(recipe,e(Unit{}))}
    case Builtin.Total{}: Fn.Code{x => False{}}
    case Builtin.SingleValued{}: Fn.Code{x => False{}}
    case Builtin.Inclusion{}: Fn.Code{x => False{}}
    case Builtin.TargetMultiplicity{range}: Fn.Code{x => False{}}
    case Builtin.SourceMultiplicity{range}: Fn.Code{x => False{}}

def set_target_same(+recipe: Recipe.Code,+p: Builtin.Symbol,+b: Graph.Code<Arity.vertices(p),Arity.edges(p),Recipe.Classes(recipe),Recipe.Maps(recipe)>,+c: Graph.Code<Arity.vertices(p),Arity.edges(p),Recipe.Classes(recipe),Recipe.Maps(recipe)>,
    same: Graph.Same(Arity.vertices(p),Arity.edges(p),Recipe.Classes(recipe),Recipe.Maps(recipe),b,c)) -> Fn.Same(Unit,Bool,set_target(recipe,p,b),set_target(recipe,p,c)):
  match p:
    case Builtin.Inverse{}: x => {==}
    case Builtin.Commutation{}: x => {==}
    case Builtin.KeyFamily{n}: x => {==}
    case Builtin.Cover{n}: x => {==}
    case Builtin.Disjoint{n}: x => {==}
    case Builtin.SetValued{}:
      match b c:
        case Graph.Code{bv,Fn.Code{be}} Graph.Code{cv,Fn.Code{ce}}:
          match same:
            case (vertices,edges): x => Equal.cong(Recipe.Maps(recipe),Bool,is_target(recipe),be(Unit{}),ce(Unit{}),edges(Unit{}))
    case Builtin.Total{}: x => {==}
    case Builtin.SingleValued{}: x => {==}
    case Builtin.Inclusion{}: x => {==}
    case Builtin.TargetMultiplicity{range}: x => {==}
    case Builtin.SourceMultiplicity{range}: x => {==}

def set_target_path(+recipe: Recipe.Code,+p: Builtin.Symbol,+q: Builtin.Symbol,+eq: {p == q : Builtin.Symbol},+b: Graph.Code<Arity.vertices(p),Arity.edges(p),Recipe.Classes(recipe),Recipe.Maps(recipe)>) ->
    @+c: Graph.Code<Arity.vertices(q),Arity.edges(q),Recipe.Classes(recipe),Recipe.Maps(recipe)> ->
      Graph.Same(Arity.vertices(q),Arity.edges(q),Recipe.Classes(recipe),Recipe.Maps(recipe),Formula.cast(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),p,q,eq,b),c) ->
      Fn.Same(Unit,Bool,set_target(recipe,p,b),set_target(recipe,q,c)):
  %h@eq : @+c: Graph.Code<Arity.vertices(_),Arity.edges(_),Recipe.Classes(recipe),Recipe.Maps(recipe)> ->
      Graph.Same(Arity.vertices(_),Arity.edges(_),Recipe.Classes(recipe),Recipe.Maps(recipe),Formula.cast(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),p,_,h,b),c) ->
      Fn.Same(Unit,Bool,set_target(recipe,p,b),set_target(recipe,_,c))
  c => same => set_target_same(recipe,p,b,c,same)

def set_target_observe(+recipe: Recipe.Code,f: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe)>) -> Fn.Code<Unit,Bool>:
  match f:
    case Formula.Formula{p,b}: set_target(recipe,p,b)

# [proof->req~clafer-individual-shapes~1]
def set_target_respects(+recipe: Recipe.Code,+f: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe)>,+g: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe)>,
    same: Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),f,g)) -> Fn.Same(Unit,Bool,set_target_observe(recipe,f),set_target_observe(recipe,g)):
  match f g:
    case Formula.Formula{p,b} Formula.Formula{q,c}:
      match same:
        case (eq,maps): set_target_path(recipe,p,q,eq,b,c,maps)

def key_deref(+recipe: Recipe.Code,p: Builtin.Symbol,b: Graph.Code<Arity.vertices(p),Arity.edges(p),Recipe.Classes(recipe),Recipe.Maps(recipe)>) -> Fn.Code<Unit,Bool>:
  match p:
    case Builtin.Inverse{}: Fn.Code{x => False{}}
    case Builtin.Commutation{}: Fn.Code{x => False{}}
    case Builtin.KeyFamily{n}:
      match n:
        case 0n: Fn.Code{x => False{}}
        case 1n+k:
          match b:
            case Graph.Code{v,Fn.Code{e}}: Fn.Code{x => is_deref(recipe,e(Index.ZeroIndex{}))}
    case Builtin.Cover{n}: Fn.Code{x => False{}}
    case Builtin.Disjoint{n}: Fn.Code{x => False{}}
    case Builtin.SetValued{}: Fn.Code{x => False{}}
    case Builtin.Total{}: Fn.Code{x => False{}}
    case Builtin.SingleValued{}: Fn.Code{x => False{}}
    case Builtin.Inclusion{}: Fn.Code{x => False{}}
    case Builtin.TargetMultiplicity{range}: Fn.Code{x => False{}}
    case Builtin.SourceMultiplicity{range}: Fn.Code{x => False{}}

def key_deref_same(+recipe: Recipe.Code,+p: Builtin.Symbol,+b: Graph.Code<Arity.vertices(p),Arity.edges(p),Recipe.Classes(recipe),Recipe.Maps(recipe)>,+c: Graph.Code<Arity.vertices(p),Arity.edges(p),Recipe.Classes(recipe),Recipe.Maps(recipe)>,
    same: Graph.Same(Arity.vertices(p),Arity.edges(p),Recipe.Classes(recipe),Recipe.Maps(recipe),b,c)) -> Fn.Same(Unit,Bool,key_deref(recipe,p,b),key_deref(recipe,p,c)):
  match p:
    case Builtin.Inverse{}: x => {==}
    case Builtin.Commutation{}: x => {==}
    case Builtin.KeyFamily{n}:
      match n:
        case 0n: x => {==}
        case 1n+k:
          match b c:
            case Graph.Code{bv,Fn.Code{be}} Graph.Code{cv,Fn.Code{ce}}:
              match same:
                case (vertices,edges): x => Equal.cong(Recipe.Maps(recipe),Bool,is_deref(recipe),be(Index.ZeroIndex{}),ce(Index.ZeroIndex{}),edges(Index.ZeroIndex{}))
    case Builtin.Cover{n}: x => {==}
    case Builtin.Disjoint{n}: x => {==}
    case Builtin.SetValued{}: x => {==}
    case Builtin.Total{}: x => {==}
    case Builtin.SingleValued{}: x => {==}
    case Builtin.Inclusion{}: x => {==}
    case Builtin.TargetMultiplicity{range}: x => {==}
    case Builtin.SourceMultiplicity{range}: x => {==}

def key_deref_path(+recipe: Recipe.Code,+p: Builtin.Symbol,+q: Builtin.Symbol,+eq: {p == q : Builtin.Symbol},+b: Graph.Code<Arity.vertices(p),Arity.edges(p),Recipe.Classes(recipe),Recipe.Maps(recipe)>) ->
    @+c: Graph.Code<Arity.vertices(q),Arity.edges(q),Recipe.Classes(recipe),Recipe.Maps(recipe)> ->
      Graph.Same(Arity.vertices(q),Arity.edges(q),Recipe.Classes(recipe),Recipe.Maps(recipe),Formula.cast(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),p,q,eq,b),c) ->
      Fn.Same(Unit,Bool,key_deref(recipe,p,b),key_deref(recipe,q,c)):
  %h@eq : @+c: Graph.Code<Arity.vertices(_),Arity.edges(_),Recipe.Classes(recipe),Recipe.Maps(recipe)> ->
      Graph.Same(Arity.vertices(_),Arity.edges(_),Recipe.Classes(recipe),Recipe.Maps(recipe),Formula.cast(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),p,_,h,b),c) ->
      Fn.Same(Unit,Bool,key_deref(recipe,p,b),key_deref(recipe,_,c))
  c => same => key_deref_same(recipe,p,b,c,same)

def key_deref_observe(+recipe: Recipe.Code,f: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe)>) -> Fn.Code<Unit,Bool>:
  match f:
    case Formula.Formula{p,b}: key_deref(recipe,p,b)

# [proof->req~clafer-individual-shapes~1]
def key_deref_respects(+recipe: Recipe.Code,+f: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe)>,+g: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe)>,
    same: Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),f,g)) -> Fn.Same(Unit,Bool,key_deref_observe(recipe,f),key_deref_observe(recipe,g)):
  match f g:
    case Formula.Formula{p,b} Formula.Formula{q,c}:
      match same:
        case (eq,maps): key_deref_path(recipe,p,q,eq,b,c,maps)

