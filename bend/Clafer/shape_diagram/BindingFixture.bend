import Base
import ./Bindings.bend as Bindings
import ../shape/Recipe.bend as Recipe
import ../shape/Roles.bend as Roles
import ../shape/Slots.bend as Slots
import ../syntax/Data.bend as Syntax
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Fixture.bend as Logic

def recipe(kind: Syntax.DeclKind,parent: Bool) -> Recipe.Code:
  Recipe.Code{kind,parent,Name.Name{"相机📷",{==}},Builtin.Range{2n,Builtin.Finite{5n}}}

def set() -> Recipe.Code:
  recipe(Syntax.ReferenceSet{},True{})

def bag() -> Recipe.Code:
  recipe(Syntax.ReferenceBag{},True{})

def flip(i: Index.At(2n)) -> Index.At(2n):
  match i:
    case Index.ZeroIndex{}: Index.NextIndex{Index.ZeroIndex{}}
    case Index.NextIndex{Index.ZeroIndex{}}: Index.ZeroIndex{}
    case Index.NextIndex{Index.NextIndex{empty}}: Index.absurd(Index.At(2n),empty)

def swapped_vertex(v: Arity.Fan<Index.At(2n)>) -> Recipe.Classes(set()):
  match v:
    case Arity.Center{}: Slots.HeadClass{}
    case Arity.Member{i}: Bindings.key_member(set(),Unit{},Unit{},flip(i))

def swapped_edge(i: Index.At(2n)) -> Recipe.Maps(set()):
  Bindings.key_edge(set(),Unit{},Unit{},flip(i))

# Swapping both outer vertices and their projections preserves full incidence.
def swapped() -> Graph.Code<Arity.Fan<Index.At(2n)>,Index.At(2n),Recipe.Classes(set()),Recipe.Maps(set())>:
  Graph.Code{Fn.Code{swapped_vertex},Fn.Code{swapped_edge}}

def swapped_at(+i: Index.At(2n)) -> Graph.EdgeAt(Arity.Fan<Index.At(2n)>,Index.At(2n),Recipe.Classes(set()),Recipe.Maps(set()),Arity.fan_out(2n),Recipe.graph(set()),swapped(),i):
  match i:
    case Index.ZeroIndex{}: (Slots.DereferenceMap{Unit{}},({==},({==},{==})))
    case Index.NextIndex{Index.ZeroIndex{}}: (Slots.ParentMap{Unit{}},({==},({==},{==})))
    case Index.NextIndex{Index.NextIndex{empty}}:
      Index.absurd(Graph.EdgeAt(Arity.Fan<Index.At(2n)>,Index.At(2n),Recipe.Classes(set()),Recipe.Maps(set()),Arity.fan_out(2n),Recipe.graph(set()),swapped(),i),empty)

# [proof->req~clafer-individual-shapes~1]
def swapped_valid() -> Graph.Valid(Arity.Fan<Index.At(2n)>,Index.At(2n),Recipe.Classes(set()),Recipe.Maps(set()),Arity.fan_out(2n),Recipe.graph(set()),swapped()):
  (v => (swapped_vertex(v),{==}),swapped_at)

def key(flag: Bool) -> Graph.Code<Arity.Fan<Index.At(2n)>,Index.At(2n),Recipe.Classes(set()),Recipe.Maps(set())>:
  match flag:
    case False{}: swapped()
    case True{}: Bindings.key(set(),Unit{},Unit{})

# [proof->req~clafer-individual-shapes~1]
def key_valid(+flag: Bool) -> Graph.Valid(Arity.Fan<Index.At(2n)>,Index.At(2n),Recipe.Classes(set()),Recipe.Maps(set()),Arity.fan_out(2n),Recipe.graph(set()),key(flag)):
  match flag:
    case False{}: swapped_valid()
    case True{}: Bindings.key_valid(set(),Unit{},Unit{})

def role_number(-recipe: Recipe.Code,edge: Recipe.Maps(recipe)) -> Nat:
  match edge:
    case Slots.HeadMap{p}: 0n
    case Slots.ParentMap{p}: 1n
    case Slots.DereferenceMap{r}: 2n
    case Slots.TargetMap{p,r}: 3n

def image(+flag: Bool,+i: Index.At(2n)) -> Recipe.Maps(set()):
  match flag:
    case False{}: swapped_edge(i)
    case True{}: Bindings.key_edge(set(),Unit{},Unit{},i)

def live(+flag: Bool) -> Fn.Realizes(Index.At(2n),Recipe.Maps(set()),Graph.edge_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Recipe.Classes(set()),Recipe.Maps(set()),key(flag))):
  match flag:
    case False{}: i => (swapped_edge(i),{==})
    case True{}: i => (Bindings.key_edge(set(),Unit{},Unit{},i),{==})

def observed(+flag: Bool,+i: Index.At(2n)) -> Recipe.Maps(set()):
  Fn.observe(Index.At(2n),Recipe.Maps(set()),Graph.edge_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Recipe.Classes(set()),Recipe.Maps(set()),key(flag)),i,live(flag))

# [proof->req~clafer-individual-shapes~1]
def image_exact(+flag: Bool,+i: Index.At(2n)) -> {observed(flag,i) == image(flag,i) : Recipe.Maps(set())}:
  match flag:
    case False{}: {==}
    case True{}: {==}

def is_parent(edge: Recipe.Maps(set())) -> Bool:
  match edge:
    case Slots.HeadMap{p}: False{}
    case Slots.ParentMap{p}: True{}
    case Slots.DereferenceMap{r}: False{}
    case Slots.TargetMap{p,r}: False{}

# [proof->req~clafer-individual-shapes~1]
def swapped_not_same(same: Graph.Same(Arity.Fan<Index.At(2n)>,Index.At(2n),Recipe.Classes(set()),Recipe.Maps(set()),Bindings.key(set(),Unit{},Unit{}),swapped())) -> Empty:
  match same:
    case (vertices,edges): Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Recipe.Maps(set()),Bool,is_parent,Slots.ParentMap{Unit{}},Slots.DereferenceMap{Unit{}},edges(Index.ZeroIndex{}))))

def root_vertex(v: Arity.Fan<Index.At(2n)>) -> Recipe.Classes(recipe(Syntax.ReferenceSet{},False{})):
  match v:
    case Arity.Center{}: Slots.HeadClass{}
    case Arity.Member{i}: Slots.TargetClass{Unit{}}

def root_key() -> Graph.Code<Arity.Fan<Index.At(2n)>,Index.At(2n),Recipe.Classes(recipe(Syntax.ReferenceSet{},False{})),Recipe.Maps(recipe(Syntax.ReferenceSet{},False{}))>:
  Graph.Code{Fn.Code{root_vertex},Fn.Code{i => Slots.DereferenceMap{Unit{}}}}

# Repeated dereference images give an admitted full key formula even though
# no key is declared for this parentless recipe.
# [proof->req~clafer-individual-shapes~1]
def root_key_valid() -> Graph.Valid(Arity.Fan<Index.At(2n)>,Index.At(2n),Recipe.Classes(recipe(Syntax.ReferenceSet{},False{})),Recipe.Maps(recipe(Syntax.ReferenceSet{},False{})),Arity.fan_out(2n),Recipe.graph(recipe(Syntax.ReferenceSet{},False{})),root_key()):
  (v => (root_vertex(v),{==}),i => (Slots.DereferenceMap{Unit{}},({==},({==},{==}))))
