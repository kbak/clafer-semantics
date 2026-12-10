import Base
import ./Id.bend as Id
import ./Bank.bend as LocalBank
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_formulas/Arguments.bend as Arguments
import ../mcs_formulas/Bag.bend as Bag
import ../mcs_formulas/Code.bend as BankCode
import ../mcs_formulas/WellFormed.bend as WellFormed
import ../syntax/Defaults.bend as Defaults
import ../../FormalCD/structure/Arrow.bend as Arrow
import ../../FormalCD/vocabulary/Builtins.bend as Builtins
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/ambient/Vertex.bend as Box
import ../../DPGraph/isomorphism/Iso.bend as Relation
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# SoSyM Figure 16/Table 4, §5.5 and §6.2.4; Clafer.Compile.LocalId.arg,
# argument_owner, sameBag_owner, key_unique and localFormulas_wellFormed.

def arg_at(-C: Data, -root: C, -lookup: C -> Family.Row<C>,
    +id: Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>) ->
    Arguments.Args(Builtin.Symbol,Arity.vertices,Arity.edges,C,
      Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.formula_at(C,root,lookup,id)):
  match id:
    case Id.SetValued{c,map,ordinary}: Box.Box{Unit{}}
    case Id.Multiplicity{c,map}: Box.Box{Unit{}}
    case Id.Inclusion{c,slot}: Box.Box{Unit{}}
    case Id.Inverse{c,parent}: Box.Box{False{}}
    case Id.Commutation{c,parent,reference}: Box.Box{Arity.FirstArrow{}}
    case Id.LiteralKey{c,set,parent}: Box.Box{Index.ZeroIndex{}}

# [proof->req~clafer-compile-formulas~1]
def arg(-C: Data, +family: Family.Code<C>) ->
    WellFormed.TotalArgs(C,C,Occurrence.MapId<C,family>,Id.LocalId<C,family>,
      Builtin.Symbol,Arity.vertices,Arity.edges,LocalBank.code(C,family)):
  match family:
    case Family.Code{root,Fn.Code{lookup}}: id => arg_at(C,root,lookup,id)

def ArgOwnerAt(-C: Data, family: Family.Code<C>, -id: Id.LocalId<C,family>, -A: Data,
    eval: Fn.Code<A,Occurrence.MapId<C,family>>, -a: A) -> Data:
  match eval:
    case Fn.Code{f}: {Occurrence.owner(C,family,f(a)) == Id.owner(C,family,id) : C}

def ArgumentOwner(-C: Data, +family: Family.Code<C>) -> Type:
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      @+id: Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}> ->
      @+a: Arguments.Args(Builtin.Symbol,Arity.vertices,Arity.edges,C,
        Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.formula_at(C,root,lookup,id)) ->
      ArgOwnerAt(C,Family.Code{root,Fn.Code{lookup}},id,
        Arguments.Args(Builtin.Symbol,Arity.vertices,Arity.edges,C,
          Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.formula_at(C,root,lookup,id)),
        Arguments.evaluation(Builtin.Symbol,Arity.vertices,Arity.edges,C,
          Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.formula_at(C,root,lookup,id)),a)

def SameBagOwner(-C: Data, +family: Family.Code<C>) -> Type:
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      @+i: Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}> ->
      @+j: Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}> ->
      Arguments.SameBag(Builtin.Symbol,Arity.vertices,Arity.edges,C,
        Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        LocalBank.formula_at(C,root,lookup,i),LocalBank.formula_at(C,root,lookup,j)) ->
      {Id.owner(C,Family.Code{root,Fn.Code{lookup}},i) == Id.owner(C,Family.Code{root,Fn.Code{lookup}},j) : C}

def argument_owner_at(-C: Data, -root: C, -lookup: C -> Family.Row<C>,
    +id: Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>,
    +a: Arguments.Args(Builtin.Symbol,Arity.vertices,Arity.edges,C,
      Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.formula_at(C,root,lookup,id))) ->
    ArgOwnerAt(C,Family.Code{root,Fn.Code{lookup}},id,
      Arguments.Args(Builtin.Symbol,Arity.vertices,Arity.edges,C,
        Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.formula_at(C,root,lookup,id)),
      Arguments.evaluation(Builtin.Symbol,Arity.vertices,Arity.edges,C,
        Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.formula_at(C,root,lookup,id)),a):
  match id:
    case Id.SetValued{c,map,ordinary}:
      match a:
        case Box.Box{Unit{}}: {==}
    case Id.Multiplicity{c,map}:
      match a:
        case Box.Box{Unit{}}: {==}
    case Id.Inclusion{c,slot}:
      match a:
        case Box.Box{Unit{}}: {==}
    case Id.Inverse{c,parent}:
      match a:
        case Box.Box{False{}}: {==}
        case Box.Box{True{}}: {==}
    case Id.Commutation{c,parent,reference}:
      match a:
        case Box.Box{Arity.FirstArrow{}}: {==}
        case Box.Box{Arity.SecondArrow{}}: {==}
        case Box.Box{Arity.DirectArrow{}}: {==}
    case Id.LiteralKey{c,set,parent}:
      match a:
        case Box.Box{Index.ZeroIndex{}}: {==}
        case Box.Box{Index.NextIndex{Index.ZeroIndex{}}}: {==}
        case Box.Box{Index.NextIndex{Index.NextIndex{empty}}}: {==}

# [proof->req~clafer-compile-formulas~1]
def argument_owner(-C: Data, +family: Family.Code<C>) -> ArgumentOwner(C,family):
  match family:
    case Family.Code{root,Fn.Code{lookup}}: id => a => argument_owner_at(C,root,lookup,id,a)

def finish_witness(-L: Data, -K: Data, -E: Data, -l: L -> E, -r: K -> E, -code: Relation.Code<L,K>,
    +x: L, preserves: @+u: L -> @+v: K -> Relation.Core(L,K,code,u,v) -> {r(v) == l(u) : E},
    found: &y: K -> Relation.Core(L,K,code,x,y)) -> &y: K -> {l(x) == r(y) : E}:
  match found:
    case (y,core):
      +y: K = y
      (y,Equal.sym(E,r(y),l(x),preserves(x,y,core)))

def SameEval(-L: Data, -K: Data, -E: Data, left: Fn.Code<L,E>, right: Fn.Code<K,E>, -x: L, -y: K) -> Data:
  match left right:
    case Fn.Code{l} Fn.Code{r}: {l(x) == r(y) : E}

def witness_arrow(-L: Data, -K: Data, -E: Data, +left: Fn.Code<L,E>, +right: Fn.Code<K,E>,
    +x: L, bag: Bag.Bijection<L,K,E,left,right>) ->
    &y: K -> SameEval(L,K,E,left,right,x,y):
  match left right:
    case Fn.Code{l} Fn.Code{r}:
      match bag:
        case Bag.Bijection{code,forth,back,out,into,preserves}:
          finish_witness(L,K,E,l,r,code,x,preserves,forth(x))

def owner_from_eval(-C: Data, -family: Family.Code<C>, -i: Id.LocalId<C,family>, -j: Id.LocalId<C,family>,
    -L: Data, -K: Data, left: Fn.Code<L,Occurrence.MapId<C,family>>, right: Fn.Code<K,Occurrence.MapId<C,family>>,
    -x: L, -y: K,
    oi: ArgOwnerAt(C,family,i,L,left,x), oj: ArgOwnerAt(C,family,j,K,right,y),
    same: SameEval(L,K,Occurrence.MapId<C,family>,left,right,x,y)) ->
    {Id.owner(C,family,i) == Id.owner(C,family,j) : C}:
  match left right:
    case Fn.Code{l} Fn.Code{r}:
      %oi : {_ == Id.owner(C,family,j) : C}
      %oj : {Occurrence.owner(C,family,l(x)) == _ : C}
      Occurrence.owner_unique(C,family,l(x),r(y),same)

def eval_at(-C: Data, -root: C, -lookup: C -> Family.Row<C>,
    +id: Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>) ->
    Fn.Code<Arguments.Args(Builtin.Symbol,Arity.vertices,Arity.edges,C,
      Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.formula_at(C,root,lookup,id)),
      Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>>:
  match id:
    case Id.SetValued{c,map,ordinary}:
      Arguments.evaluation(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        Formula.Formula{Builtin.SetValued{},Arrow.set_valued(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,Builtins.code(),LocalBank.role_graph(C,root,lookup),Occurrence.Ordinary{c,map})})
    case Id.Multiplicity{c,map}:
      Arguments.evaluation(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        Formula.Formula{Builtin.TargetMultiplicity{Defaults.one()},Arrow.binding(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.role_graph(C,root,lookup),Occurrence.Ordinary{c,map})})
    case Id.Inclusion{c,slot}:
      Arguments.evaluation(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        Formula.Formula{Builtin.Inclusion{},Arrow.inclusion(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,Builtins.code(),LocalBank.role_graph(C,root,lookup),Occurrence.Inclusion{c,slot})})
    case Id.Inverse{c,parent}:
      Arguments.evaluation(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        Formula.Formula{Builtin.Inverse{},Graph.compose(Arity.Opposite,Bool,Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
          LocalBank.inverse_local(C,lookup,c,parent),LocalBank.role_binding(C,root,lookup,c))})
    case Id.Commutation{c,parent,reference}:
      Arguments.evaluation(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        Formula.Formula{Builtin.Commutation{},Graph.compose(Arity.Triangle,Arity.TriangleEdge,Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
          LocalBank.triangle_local(C,lookup,c,parent,reference),LocalBank.role_binding(C,root,lookup,c))})
    case Id.LiteralKey{c,set,parent}:
      Arguments.evaluation(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        Formula.Formula{Builtin.KeyFamily{2n},Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
          LocalBank.key_local(C,lookup,c,set,parent),LocalBank.role_binding(C,root,lookup,c))})

def eval_eq_at(-C: Data, -root: C, -lookup: C -> Family.Row<C>,
    +id: Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>) ->
    {eval_at(C,root,lookup,id) ==
     Arguments.evaluation(Builtin.Symbol,Arity.vertices,Arity.edges,C,
       Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.formula_at(C,root,lookup,id)) :
     Fn.Code<Arguments.Args(Builtin.Symbol,Arity.vertices,Arity.edges,C,
       Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.formula_at(C,root,lookup,id)),
       Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>>}:
  match id:
    case Id.SetValued{c,map,ordinary}: {==}
    case Id.Multiplicity{c,map}: {==}
    case Id.Inclusion{c,slot}: {==}
    case Id.Inverse{c,parent}: {==}
    case Id.Commutation{c,parent,reference}: {==}
    case Id.LiteralKey{c,set,parent}: {==}

def cast_arg_owner(-C: Data, -family: Family.Code<C>, -id: Id.LocalId<C,family>, -A: Data,
    -left: Fn.Code<A,Occurrence.MapId<C,family>>, -right: Fn.Code<A,Occurrence.MapId<C,family>>,
    -a: A, eq: {left == right : Fn.Code<A,Occurrence.MapId<C,family>>},
    owner: ArgOwnerAt(C,family,id,A,right,a)) -> ArgOwnerAt(C,family,id,A,left,a):
  %Equal.sym(Fn.Code<A,Occurrence.MapId<C,family>>,left,right,eq) : ArgOwnerAt(C,family,id,A,_,a)
  owner

def cast_bag(-L: Data, -K: Data, -E: Data,
    -l1: Fn.Code<L,E>, -l2: Fn.Code<L,E>, -r1: Fn.Code<K,E>, -r2: Fn.Code<K,E>,
    el: {l1 == l2 : Fn.Code<L,E>}, er: {r1 == r2 : Fn.Code<K,E>},
    bag: Bag.Bijection<L,K,E,l2,r2>) -> Bag.Bijection<L,K,E,l1,r1>:
  %Equal.sym(Fn.Code<L,E>,l1,l2,el) : Bag.Bijection<L,K,E,_,r1>
  %Equal.sym(Fn.Code<K,E>,r1,r2,er) : Bag.Bijection<L,K,E,l2,_>
  bag

def finish_bag_owner(-C: Data, -root: C, -lookup: C -> Family.Row<C>,
    +i: Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>,
    +j: Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>,
    w: &b: Arguments.Args(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.formula_at(C,root,lookup,j)) ->
      SameEval(Arguments.Args(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.formula_at(C,root,lookup,i)),
               Arguments.Args(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.formula_at(C,root,lookup,j)),
               Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
               eval_at(C,root,lookup,i),eval_at(C,root,lookup,j),
               arg_at(C,root,lookup,i),b)) ->
    {Id.owner(C,Family.Code{root,Fn.Code{lookup}},i) == Id.owner(C,Family.Code{root,Fn.Code{lookup}},j) : C}:
  match w:
    case (b,same_map):
      +b = b
      owner_from_eval(C,Family.Code{root,Fn.Code{lookup}},i,j,
        Arguments.Args(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.formula_at(C,root,lookup,i)),
        Arguments.Args(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.formula_at(C,root,lookup,j)),
        eval_at(C,root,lookup,i),eval_at(C,root,lookup,j),
        arg_at(C,root,lookup,i),b,
        cast_arg_owner(C,Family.Code{root,Fn.Code{lookup}},i,
          Arguments.Args(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.formula_at(C,root,lookup,i)),
          eval_at(C,root,lookup,i),Arguments.evaluation(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.formula_at(C,root,lookup,i)),
          arg_at(C,root,lookup,i),eval_eq_at(C,root,lookup,i),argument_owner_at(C,root,lookup,i,arg_at(C,root,lookup,i))),
        cast_arg_owner(C,Family.Code{root,Fn.Code{lookup}},j,
          Arguments.Args(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.formula_at(C,root,lookup,j)),
          eval_at(C,root,lookup,j),Arguments.evaluation(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.formula_at(C,root,lookup,j)),
          b,eval_eq_at(C,root,lookup,j),argument_owner_at(C,root,lookup,j,b)),
        same_map)

def same_bag_owner_at(-C: Data, -root: C, -lookup: C -> Family.Row<C>,
    +i: Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>,
    +j: Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>,
    bag: Arguments.SameBag(Builtin.Symbol,Arity.vertices,Arity.edges,C,
      Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
      LocalBank.formula_at(C,root,lookup,i),LocalBank.formula_at(C,root,lookup,j))) ->
    {Id.owner(C,Family.Code{root,Fn.Code{lookup}},i) == Id.owner(C,Family.Code{root,Fn.Code{lookup}},j) : C}:
  finish_bag_owner(C,root,lookup,i,j,witness_arrow(
      Arguments.Args(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.formula_at(C,root,lookup,i)),
      Arguments.Args(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.formula_at(C,root,lookup,j)),
      Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
      eval_at(C,root,lookup,i),eval_at(C,root,lookup,j),
      arg_at(C,root,lookup,i),
      cast_bag(
        Arguments.Args(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.formula_at(C,root,lookup,i)),
        Arguments.Args(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.formula_at(C,root,lookup,j)),
        Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        eval_at(C,root,lookup,i),Arguments.evaluation(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.formula_at(C,root,lookup,i)),
        eval_at(C,root,lookup,j),Arguments.evaluation(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.formula_at(C,root,lookup,j)),
        eval_eq_at(C,root,lookup,i),eval_eq_at(C,root,lookup,j),bag)))

# [proof->req~clafer-compile-formulas~1]
def same_bag_owner(-C: Data, +family: Family.Code<C>) -> SameBagOwner(C,family):
  match family:
    case Family.Code{root,Fn.Code{lookup}}: i => j => bag => same_bag_owner_at(C,root,lookup,i,j,bag)

def build_set_valued(-C: Data, -root: C, -lookup: C -> Family.Row<C>,
    default_id: Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>,
    +c: C, +m: Family.MapBox<C,lookup,c>, +b: Bool,
    eq: {Id.is_ordinary(Occurrence.mode_function(C,root,lookup,Occurrence.Ordinary{c,m})) == b : Bool}) ->
    Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>:
  match b:
    case True{}: Id.SetValued{c,m,eq}
    case False{}: default_id

def map_to_set_valued(-C: Data, -root: C, lookup: C -> Family.Row<C>,
    default_id: Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>,
    map: Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>) ->
    Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>:
  match map:
    case Occurrence.Ordinary{c,m}:
      build_set_valued(C,root,lookup,default_id,c,m,
        Id.is_ordinary(Occurrence.mode_function(C,root,lookup,Occurrence.Ordinary{c,m})),{==})
    case Occurrence.Inclusion{c,slot}: default_id

def build_set_true_fn(-C: Data, +root: C, -lookup: C -> Family.Row<C>,
    -default_id: Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>,
    +c: C, +m: Family.MapBox<C,lookup,c>, -b: Bool,
    +o: {Id.is_ordinary(Occurrence.mode_function(C,root,lookup,Occurrence.Ordinary{c,m})) == True{} : Bool},
    b_true: {True{} == b : Bool}) ->
    @+e: {Id.is_ordinary(Occurrence.mode_function(C,root,lookup,Occurrence.Ordinary{c,m})) == b : Bool} ->
      {Id.SetValued{c,m,o} == build_set_valued(C,root,lookup,default_id,c,m,b,e) : Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>}:
  %b_true : @+e: {Id.is_ordinary(Occurrence.mode_function(C,root,lookup,Occurrence.Ordinary{c,m})) == _ : Bool} ->
    {Id.SetValued{c,m,o} == build_set_valued(C,root,lookup,default_id,c,m,_,e) : Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>}
  e => Id.same_set_valued(C,Family.Code{root,Fn.Code{lookup}},c,m,o,e)

def build_set_true(-C: Data, +root: C, -lookup: C -> Family.Row<C>,
    -default_id: Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>,
    +c: C, +m: Family.MapBox<C,lookup,c>, -b: Bool,
    +eq_b: {Id.is_ordinary(Occurrence.mode_function(C,root,lookup,Occurrence.Ordinary{c,m})) == b : Bool},
    +o: {Id.is_ordinary(Occurrence.mode_function(C,root,lookup,Occurrence.Ordinary{c,m})) == True{} : Bool},
    b_true: {b == True{} : Bool}) ->
    {Id.SetValued{c,m,o} == build_set_valued(C,root,lookup,default_id,c,m,b,eq_b) : Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>}:
  build_set_true_fn(C,root,lookup,default_id,c,m,b,o,Equal.sym(Bool,b,True{},b_true))(eq_b)

def set_valued_from_maps(-C: Data, +root: C, -lookup: C -> Family.Row<C>,
    +c1: C, +m1: Family.MapBox<C,lookup,c1>, +o1: Id.OrdinaryAt(C,Family.Code{root,Fn.Code{lookup}},c1,m1),
    +c2: C, +m2: Family.MapBox<C,lookup,c2>, +o2: Id.OrdinaryAt(C,Family.Code{root,Fn.Code{lookup}},c2,m2),
    same_map: {Occurrence.Ordinary{c1,m1} == Occurrence.Ordinary{c2,m2} : Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>}) ->
    {Id.SetValued{c1,m1,o1} == Id.SetValued{c2,m2,o2} : Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>}:
  +d: Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}> = Id.SetValued{c1,m1,o1}
  %Equal.sym(Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>,Id.SetValued{c1,m1,o1},
    map_to_set_valued(C,root,lookup,d,Occurrence.Ordinary{c1,m1}),
    build_set_true(C,root,lookup,d,c1,m1,Id.is_ordinary(Occurrence.mode_function(C,root,lookup,Occurrence.Ordinary{c1,m1})),{==},o1,o1)) : {_ == Id.SetValued{c2,m2,o2} : Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>}
  %Equal.sym(Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>,Id.SetValued{c2,m2,o2},
    map_to_set_valued(C,root,lookup,d,Occurrence.Ordinary{c2,m2}),
    build_set_true(C,root,lookup,d,c2,m2,Id.is_ordinary(Occurrence.mode_function(C,root,lookup,Occurrence.Ordinary{c2,m2})),{==},o2,o2)) : {map_to_set_valued(C,root,lookup,d,Occurrence.Ordinary{c1,m1}) == _ : Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>}
  Equal.cong(Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>,
    map_to_set_valued(C,root,lookup,d),Occurrence.Ordinary{c1,m1},Occurrence.Ordinary{c2,m2},same_map)

def map_to_mult(-C: Data, -family: Family.Code<C>, default_id: Id.LocalId<C,family>,
    map: Occurrence.MapId<C,family>) -> Id.LocalId<C,family>:
  match map:
    case Occurrence.Ordinary{c,m}: Id.Multiplicity{c,m}
    case Occurrence.Inclusion{c,slot}: default_id

def map_to_incl(-C: Data, -family: Family.Code<C>, default_id: Id.LocalId<C,family>,
    map: Occurrence.MapId<C,family>) -> Id.LocalId<C,family>:
  match map:
    case Occurrence.Ordinary{c,m}: default_id
    case Occurrence.Inclusion{c,slot}: Id.Inclusion{c,slot}

def unary_arrow(-E: Data, -left_val: E, -right_val: E,
    w: &y: Box.Box<Unit> -> SameEval(Box.Box<Unit>,Box.Box<Unit>,E,Fn.Code{x => left_val},Fn.Code{x => right_val},Box.Box{Unit{}},y)) ->
    {left_val == right_val : E}:
  match w:
    case (y,eq):
      match y:
        case Box.Box{Unit{}}: eq

def symbol_tag(s: Builtin.Symbol) -> Nat:
  match s:
    case Builtin.SetValued{}: 0n
    case Builtin.TargetMultiplicity{r}: 1n
    case Builtin.Inclusion{}: 2n
    case Builtin.Inverse{}: 3n
    case Builtin.Commutation{}: 4n
    case Builtin.KeyFamily{n}: 5n
    case _: 6n

def nat_eq(a: Nat, b: Nat) -> Bool:
  match a b:
    case 0n 0n: True{}
    case 0n 1n+y: False{}
    case 1n+x 0n: False{}
    case 1n+x 1n+y: nat_eq(x,y)

def bad_id(-C: Data, -root: C, -lookup: C -> Family.Row<C>,
    -i: Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>,
    -j: Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>,
    -p: Builtin.Symbol, -q: Builtin.Symbol,
    refl_p: {nat_eq(symbol_tag(p),symbol_tag(p)) == True{} : Bool},
    neq: {nat_eq(symbol_tag(p),symbol_tag(q)) == False{} : Bool},
    eq: {p == q : Builtin.Symbol}) ->
    {i == j : Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>}:
  Logic.absurd({i == j : Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>},
    Logic.false_true(Equal.trans(Bool,False{},nat_eq(symbol_tag(p),symbol_tag(p)),True{},
      Equal.trans(Bool,False{},nat_eq(symbol_tag(p),symbol_tag(q)),nat_eq(symbol_tag(p),symbol_tag(p)),
        Equal.sym(Bool,nat_eq(symbol_tag(p),symbol_tag(q)),False{},neq),
        Equal.sym(Bool,nat_eq(symbol_tag(p),symbol_tag(p)),nat_eq(symbol_tag(p),symbol_tag(q)),
          Equal.cong(Builtin.Symbol,Bool,x => nat_eq(symbol_tag(p),symbol_tag(x)),p,q,eq))),
      refl_p)))

def inverse_owner_fn(-C: Data, +root: C, -lookup: C -> Family.Row<C>,
    +c1: C, +p1: Id.ParentAt(C,Family.Code{root,Fn.Code{lookup}},c1), -c2: C, same_c: {c1 == c2 : C}) ->
    @+q: Id.ParentAt(C,Family.Code{root,Fn.Code{lookup}},c2) ->
      {Id.Inverse{c1,p1} == Id.Inverse{c2,q} : Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>}:
  %same_c : @+q: Id.ParentAt(C,Family.Code{root,Fn.Code{lookup}},_) ->
    {Id.Inverse{c1,p1} == Id.Inverse{_,q} : Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>}
  q => Id.same_inverse(C,Family.Code{root,Fn.Code{lookup}},c1,p1,q)

def inverse_same_owner(-C: Data, +root: C, -lookup: C -> Family.Row<C>,
    +c1: C, +p1: Id.ParentAt(C,Family.Code{root,Fn.Code{lookup}},c1),
    -c2: C, +p2: Id.ParentAt(C,Family.Code{root,Fn.Code{lookup}},c2),
    same_c: {c1 == c2 : C}) ->
    {Id.Inverse{c1,p1} == Id.Inverse{c2,p2} : Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>}:
  inverse_owner_fn(C,root,lookup,c1,p1,c2,same_c)(p2)

def commutation_owner_fn(-C: Data, +root: C, -lookup: C -> Family.Row<C>,
    +c1: C, +p1: Id.ParentAt(C,Family.Code{root,Fn.Code{lookup}},c1), +r1: Id.ReferenceAt(C,Family.Code{root,Fn.Code{lookup}},c1),
    -c2: C, same_c: {c1 == c2 : C}) ->
    @+q: Id.ParentAt(C,Family.Code{root,Fn.Code{lookup}},c2) -> @+s: Id.ReferenceAt(C,Family.Code{root,Fn.Code{lookup}},c2) ->
      {Id.Commutation{c1,p1,r1} == Id.Commutation{c2,q,s} : Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>}:
  %same_c : @+q: Id.ParentAt(C,Family.Code{root,Fn.Code{lookup}},_) -> @+s: Id.ReferenceAt(C,Family.Code{root,Fn.Code{lookup}},_) ->
    {Id.Commutation{c1,p1,r1} == Id.Commutation{_,q,s} : Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>}
  q => s => Id.same_commutation(C,Family.Code{root,Fn.Code{lookup}},c1,p1,q,r1,s)

def commutation_same_owner(-C: Data, +root: C, -lookup: C -> Family.Row<C>,
    +c1: C, +p1: Id.ParentAt(C,Family.Code{root,Fn.Code{lookup}},c1), +r1: Id.ReferenceAt(C,Family.Code{root,Fn.Code{lookup}},c1),
    -c2: C, +p2: Id.ParentAt(C,Family.Code{root,Fn.Code{lookup}},c2), +r2: Id.ReferenceAt(C,Family.Code{root,Fn.Code{lookup}},c2),
    same_c: {c1 == c2 : C}) ->
    {Id.Commutation{c1,p1,r1} == Id.Commutation{c2,p2,r2} : Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>}:
  commutation_owner_fn(C,root,lookup,c1,p1,r1,c2,same_c)(p2,r2)

def key_owner_fn(-C: Data, +root: C, -lookup: C -> Family.Row<C>,
    +c1: C, +s1: Id.SetAt(C,Family.Code{root,Fn.Code{lookup}},c1), +p1: Id.ParentAt(C,Family.Code{root,Fn.Code{lookup}},c1),
    -c2: C, same_c: {c1 == c2 : C}) ->
    @+t: Id.SetAt(C,Family.Code{root,Fn.Code{lookup}},c2) -> @+q: Id.ParentAt(C,Family.Code{root,Fn.Code{lookup}},c2) ->
      {Id.LiteralKey{c1,s1,p1} == Id.LiteralKey{c2,t,q} : Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>}:
  %same_c : @+t: Id.SetAt(C,Family.Code{root,Fn.Code{lookup}},_) -> @+q: Id.ParentAt(C,Family.Code{root,Fn.Code{lookup}},_) ->
    {Id.LiteralKey{c1,s1,p1} == Id.LiteralKey{_,t,q} : Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>}
  t => q => Id.same_key(C,Family.Code{root,Fn.Code{lookup}},c1,s1,t,p1,q)

def key_same_owner(-C: Data, +root: C, -lookup: C -> Family.Row<C>,
    +c1: C, +s1: Id.SetAt(C,Family.Code{root,Fn.Code{lookup}},c1), +p1: Id.ParentAt(C,Family.Code{root,Fn.Code{lookup}},c1),
    -c2: C, +s2: Id.SetAt(C,Family.Code{root,Fn.Code{lookup}},c2), +p2: Id.ParentAt(C,Family.Code{root,Fn.Code{lookup}},c2),
    same_c: {c1 == c2 : C}) ->
    {Id.LiteralKey{c1,s1,p1} == Id.LiteralKey{c2,s2,p2} : Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>}:
  key_owner_fn(C,root,lookup,c1,s1,p1,c2,same_c)(s2,p2)

def key_unique_at(-C: Data, +root: C, -lookup: C -> Family.Row<C>,
    +i: Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>,
    +j: Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>,
    hs: {Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.formula_at(C,root,lookup,i)) ==
         Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,LocalBank.formula_at(C,root,lookup,j)) : Builtin.Symbol},
    hb: Arguments.SameBag(Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
          LocalBank.formula_at(C,root,lookup,i),LocalBank.formula_at(C,root,lookup,j))) ->
    {i == j : Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>}:
  match i:
    case Id.SetValued{c1,m1,o1}:
      match j:
        case Id.SetValued{c2,m2,o2}:
          set_valued_from_maps(C,root,lookup,c1,m1,o1,c2,m2,o2,
            unary_arrow(Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,Occurrence.Ordinary{c1,m1},Occurrence.Ordinary{c2,m2},
              witness_arrow(Box.Box<Unit>,Box.Box<Unit>,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
                Fn.Code{x => Occurrence.Ordinary{c1,m1}},Fn.Code{x => Occurrence.Ordinary{c2,m2}},Box.Box{Unit{}},hb)))
        case Id.Multiplicity{c2,m2}: bad_id(C,root,lookup,Id.SetValued{c1,m1,o1},Id.Multiplicity{c2,m2},Builtin.SetValued{},Builtin.TargetMultiplicity{LocalBank.map_range(C,lookup,c2,m2)},{==},{==},hs)
        case Id.Inclusion{c2,s2}: bad_id(C,root,lookup,Id.SetValued{c1,m1,o1},Id.Inclusion{c2,s2},Builtin.SetValued{},Builtin.Inclusion{},{==},{==},hs)
        case Id.Inverse{c2,p2}: bad_id(C,root,lookup,Id.SetValued{c1,m1,o1},Id.Inverse{c2,p2},Builtin.SetValued{},Builtin.Inverse{},{==},{==},hs)
        case Id.Commutation{c2,p2,r2}: bad_id(C,root,lookup,Id.SetValued{c1,m1,o1},Id.Commutation{c2,p2,r2},Builtin.SetValued{},Builtin.Commutation{},{==},{==},hs)
        case Id.LiteralKey{c2,s2,p2}: bad_id(C,root,lookup,Id.SetValued{c1,m1,o1},Id.LiteralKey{c2,s2,p2},Builtin.SetValued{},Builtin.KeyFamily{2n},{==},{==},hs)
    case Id.Multiplicity{c1,m1}:
      match j:
        case Id.SetValued{c2,m2,o2}: bad_id(C,root,lookup,Id.Multiplicity{c1,m1},Id.SetValued{c2,m2,o2},Builtin.TargetMultiplicity{LocalBank.map_range(C,lookup,c1,m1)},Builtin.SetValued{},{==},{==},hs)
        case Id.Multiplicity{c2,m2}:
          Equal.cong(Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>,
            map_to_mult(C,Family.Code{root,Fn.Code{lookup}},Id.Multiplicity{c1,m1}),
            Occurrence.Ordinary{c1,m1},Occurrence.Ordinary{c2,m2},
            unary_arrow(Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,Occurrence.Ordinary{c1,m1},Occurrence.Ordinary{c2,m2},
              witness_arrow(Box.Box<Unit>,Box.Box<Unit>,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
                Fn.Code{x => Occurrence.Ordinary{c1,m1}},Fn.Code{x => Occurrence.Ordinary{c2,m2}},Box.Box{Unit{}},hb)))
        case Id.Inclusion{c2,s2}: bad_id(C,root,lookup,Id.Multiplicity{c1,m1},Id.Inclusion{c2,s2},Builtin.TargetMultiplicity{LocalBank.map_range(C,lookup,c1,m1)},Builtin.Inclusion{},{==},{==},hs)
        case Id.Inverse{c2,p2}: bad_id(C,root,lookup,Id.Multiplicity{c1,m1},Id.Inverse{c2,p2},Builtin.TargetMultiplicity{LocalBank.map_range(C,lookup,c1,m1)},Builtin.Inverse{},{==},{==},hs)
        case Id.Commutation{c2,p2,r2}: bad_id(C,root,lookup,Id.Multiplicity{c1,m1},Id.Commutation{c2,p2,r2},Builtin.TargetMultiplicity{LocalBank.map_range(C,lookup,c1,m1)},Builtin.Commutation{},{==},{==},hs)
        case Id.LiteralKey{c2,s2,p2}: bad_id(C,root,lookup,Id.Multiplicity{c1,m1},Id.LiteralKey{c2,s2,p2},Builtin.TargetMultiplicity{LocalBank.map_range(C,lookup,c1,m1)},Builtin.KeyFamily{2n},{==},{==},hs)
    case Id.Inclusion{c1,s1}:
      match j:
        case Id.SetValued{c2,m2,o2}: bad_id(C,root,lookup,Id.Inclusion{c1,s1},Id.SetValued{c2,m2,o2},Builtin.Inclusion{},Builtin.SetValued{},{==},{==},hs)
        case Id.Multiplicity{c2,m2}: bad_id(C,root,lookup,Id.Inclusion{c1,s1},Id.Multiplicity{c2,m2},Builtin.Inclusion{},Builtin.TargetMultiplicity{LocalBank.map_range(C,lookup,c2,m2)},{==},{==},hs)
        case Id.Inclusion{c2,s2}:
          Equal.cong(Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>,
            map_to_incl(C,Family.Code{root,Fn.Code{lookup}},Id.Inclusion{c1,s1}),
            Occurrence.Inclusion{c1,s1},Occurrence.Inclusion{c2,s2},
            unary_arrow(Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,Occurrence.Inclusion{c1,s1},Occurrence.Inclusion{c2,s2},
              witness_arrow(Box.Box<Unit>,Box.Box<Unit>,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
                Fn.Code{x => Occurrence.Inclusion{c1,s1}},Fn.Code{x => Occurrence.Inclusion{c2,s2}},Box.Box{Unit{}},hb)))
        case Id.Inverse{c2,p2}: bad_id(C,root,lookup,Id.Inclusion{c1,s1},Id.Inverse{c2,p2},Builtin.Inclusion{},Builtin.Inverse{},{==},{==},hs)
        case Id.Commutation{c2,p2,r2}: bad_id(C,root,lookup,Id.Inclusion{c1,s1},Id.Commutation{c2,p2,r2},Builtin.Inclusion{},Builtin.Commutation{},{==},{==},hs)
        case Id.LiteralKey{c2,s2,p2}: bad_id(C,root,lookup,Id.Inclusion{c1,s1},Id.LiteralKey{c2,s2,p2},Builtin.Inclusion{},Builtin.KeyFamily{2n},{==},{==},hs)
    case Id.Inverse{c1,p1}:
      match j:
        case Id.SetValued{c2,m2,o2}: bad_id(C,root,lookup,Id.Inverse{c1,p1},Id.SetValued{c2,m2,o2},Builtin.Inverse{},Builtin.SetValued{},{==},{==},hs)
        case Id.Multiplicity{c2,m2}: bad_id(C,root,lookup,Id.Inverse{c1,p1},Id.Multiplicity{c2,m2},Builtin.Inverse{},Builtin.TargetMultiplicity{LocalBank.map_range(C,lookup,c2,m2)},{==},{==},hs)
        case Id.Inclusion{c2,s2}: bad_id(C,root,lookup,Id.Inverse{c1,p1},Id.Inclusion{c2,s2},Builtin.Inverse{},Builtin.Inclusion{},{==},{==},hs)
        case Id.Inverse{c2,p2}:
          inverse_same_owner(C,root,lookup,c1,p1,c2,p2,same_bag_owner_at(C,root,lookup,Id.Inverse{c1,p1},Id.Inverse{c2,p2},hb))
        case Id.Commutation{c2,p2,r2}: bad_id(C,root,lookup,Id.Inverse{c1,p1},Id.Commutation{c2,p2,r2},Builtin.Inverse{},Builtin.Commutation{},{==},{==},hs)
        case Id.LiteralKey{c2,s2,p2}: bad_id(C,root,lookup,Id.Inverse{c1,p1},Id.LiteralKey{c2,s2,p2},Builtin.Inverse{},Builtin.KeyFamily{2n},{==},{==},hs)
    case Id.Commutation{c1,p1,r1}:
      match j:
        case Id.SetValued{c2,m2,o2}: bad_id(C,root,lookup,Id.Commutation{c1,p1,r1},Id.SetValued{c2,m2,o2},Builtin.Commutation{},Builtin.SetValued{},{==},{==},hs)
        case Id.Multiplicity{c2,m2}: bad_id(C,root,lookup,Id.Commutation{c1,p1,r1},Id.Multiplicity{c2,m2},Builtin.Commutation{},Builtin.TargetMultiplicity{LocalBank.map_range(C,lookup,c2,m2)},{==},{==},hs)
        case Id.Inclusion{c2,s2}: bad_id(C,root,lookup,Id.Commutation{c1,p1,r1},Id.Inclusion{c2,s2},Builtin.Commutation{},Builtin.Inclusion{},{==},{==},hs)
        case Id.Inverse{c2,p2}: bad_id(C,root,lookup,Id.Commutation{c1,p1,r1},Id.Inverse{c2,p2},Builtin.Commutation{},Builtin.Inverse{},{==},{==},hs)
        case Id.Commutation{c2,p2,r2}:
          commutation_same_owner(C,root,lookup,c1,p1,r1,c2,p2,r2,same_bag_owner_at(C,root,lookup,Id.Commutation{c1,p1,r1},Id.Commutation{c2,p2,r2},hb))
        case Id.LiteralKey{c2,s2,p2}: bad_id(C,root,lookup,Id.Commutation{c1,p1,r1},Id.LiteralKey{c2,s2,p2},Builtin.Commutation{},Builtin.KeyFamily{2n},{==},{==},hs)
    case Id.LiteralKey{c1,s1,p1}:
      match j:
        case Id.SetValued{c2,m2,o2}: bad_id(C,root,lookup,Id.LiteralKey{c1,s1,p1},Id.SetValued{c2,m2,o2},Builtin.KeyFamily{2n},Builtin.SetValued{},{==},{==},hs)
        case Id.Multiplicity{c2,m2}: bad_id(C,root,lookup,Id.LiteralKey{c1,s1,p1},Id.Multiplicity{c2,m2},Builtin.KeyFamily{2n},Builtin.TargetMultiplicity{LocalBank.map_range(C,lookup,c2,m2)},{==},{==},hs)
        case Id.Inclusion{c2,s2}: bad_id(C,root,lookup,Id.LiteralKey{c1,s1,p1},Id.Inclusion{c2,s2},Builtin.KeyFamily{2n},Builtin.Inclusion{},{==},{==},hs)
        case Id.Inverse{c2,p2}: bad_id(C,root,lookup,Id.LiteralKey{c1,s1,p1},Id.Inverse{c2,p2},Builtin.KeyFamily{2n},Builtin.Inverse{},{==},{==},hs)
        case Id.Commutation{c2,p2,r2}: bad_id(C,root,lookup,Id.LiteralKey{c1,s1,p1},Id.Commutation{c2,p2,r2},Builtin.KeyFamily{2n},Builtin.Commutation{},{==},{==},hs)
        case Id.LiteralKey{c2,s2,p2}:
          key_same_owner(C,root,lookup,c1,s1,p1,c2,s2,p2,same_bag_owner_at(C,root,lookup,Id.LiteralKey{c1,s1,p1},Id.LiteralKey{c2,s2,p2},hb))

# [proof->req~clafer-compile-formulas~1]
def key_unique(-C: Data, +family: Family.Code<C>) ->
    WellFormed.LiteralKey(C,C,Occurrence.MapId<C,family>,Id.LocalId<C,family>,
      Builtin.Symbol,Arity.vertices,Arity.edges,LocalBank.code(C,family)):
  match family:
    case Family.Code{root,Fn.Code{lookup}}: i => j => hs => hb => key_unique_at(C,root,lookup,i,j,hs,hb)

# [proof->req~clafer-compile-formulas~1]
def well_formed(-C: Data, +family: Family.Code<C>) ->
    WellFormed.WellFormed<C,C,Occurrence.MapId<C,family>,Id.LocalId<C,family>,
      Builtin.Symbol,Arity.vertices,Arity.edges,LocalBank.code(C,family)>:
  WellFormed.WellFormed{arg(C,family),key_unique(C,family)}
