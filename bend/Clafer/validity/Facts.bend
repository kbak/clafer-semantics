import Base
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Lists.bend as Lists
import ../syntax/Traversal.bend as Traversal
import ./Occurrence.bend as Occurrence
import ./Rank.bend as Rank
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/semantic/Fixture.bend as Logic

# Finite products of data-valued evidence can be reused without copying an
# opaque proof callback. Every cell concerns the fixed original entries.
def All(-A: Data,-P: A -> Data,xs: List<&2,A>) -> Data:
  match xs:
    case []: Unit
    case x <> rest: Finite.Cell<P(x),All(A,P,rest)>

def get(-A: Data,+xs: List<&2,A>,-P: A -> Data,+i: Lists.At(A,xs),all: All(A,P,xs)) -> P(Lists.get(A,xs,i)):
  match xs:
    case []: Index.absurd(P(Lists.get(A,[],i)),i)
    case x <> rest:
      match i:
        case Index.ZeroIndex{}:
          match all:
            case Finite.Cell{head,tail}: head
        case Index.NextIndex{j}:
          match all:
            case Finite.Cell{head,tail}: get(A,rest,P,j,tail)

def eq_refl(+n: Nat) -> {Nat.is_eq(n,n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+p: eq_refl(p)

def eq_complete(-m: Nat,-n: Nat,same: {m == n : Nat},proof: {Nat.is_eq(m,m) == True{} : Bool}) -> {Nat.is_eq(m,n) == True{} : Bool}:
  %same : {Nat.is_eq(m,_) == True{} : Bool}
  proof

def eq_sound(+m: Nat,+n: Nat,same: {Nat.is_eq(m,n) == True{} : Bool}) -> {m == n : Nat}:
  match m:
    case 0n:
      match n:
        case 0n: {==}
        case 1n+q: Index.absurd({0n == 1n+q : Nat},Logic.false_true(same))
    case 1n+p:
      match n:
        case 0n: Index.absurd({1n+p == 0n : Nat},Logic.false_true(same))
        case 1n+q: Equal.cong(Nat,Nat,x => 1n+x,p,q,eq_sound(p,q,same))

def matches(referent: Maybe<&2,Context.DeclId>,+id: Context.DeclId) -> Bool:
  match referent:
    case None{}: False{}
    case Some{target}: Nat.is_eq(Context.decl_value(target),Context.decl_value(id))

def matches_refl(+id: Context.DeclId) -> {matches(Some{id},id) == True{} : Bool}:
  eq_refl(Context.decl_value(id))

def matches_complete(-referent: Maybe<&2,Context.DeclId>,+id: Context.DeclId,
    same: {referent == Some{id} : Maybe<&2,Context.DeclId>}) -> {matches(referent,id) == True{} : Bool}:
  Equal.trans(Bool,matches(referent,id),matches(Some{id},id),True{},
    Equal.cong(Maybe<&2,Context.DeclId>,Bool,x => matches(x,id),referent,Some{id},same),matches_refl(id))

def id_cong(+first: Context.DeclId,+second: Context.DeclId,
    equal: {Context.decl_value(first) == Context.decl_value(second) : Nat}) -> {first == second : Context.DeclId}:
  match first second:
    case Context.DeclId{m} Context.DeclId{n}: Equal.cong(Nat,Context.DeclId,x => Context.DeclId{x},m,n,equal)

def matches_sound(+referent: Maybe<&2,Context.DeclId>,+id: Context.DeclId,
    same: {matches(referent,id) == True{} : Bool}) -> {referent == Some{id} : Maybe<&2,Context.DeclId>}:
  match referent:
    case None{}: Index.absurd({None{} == Some{id} : Maybe<&2,Context.DeclId>},Logic.false_true(same))
    case Some{target}: Equal.cong(Context.DeclId,Maybe<&2,Context.DeclId>,x => Some{x},target,id,
      id_cong(target,id,eq_sound(Context.decl_value(target),Context.decl_value(id),same)))

def Guard(flag: Bool,smaller: Nat,larger: Nat) -> Data:
  match flag:
    case False{}: Unit
    case True{}: Order.LE(1n+smaller,larger)

def guard_use(+flag: Bool,-smaller: Nat,-larger: Nat,
    same: {flag == True{} : Bool}) -> Guard(flag,smaller,larger) -> Order.LE(1n+smaller,larger):
  match flag:
    case False{}: Index.absurd(Guard(False{},smaller,larger) -> Order.LE(1n+smaller,larger),Logic.false_true(same))
    case True{}: value => value

# These predicates state the original implication by a finite boolean guard;
# only identifier equality is decided, never arbitrary names or types.
def ParentCell(+child: Traversal.Located,+parent: Traversal.Located) -> Data:
  Guard(matches(Traversal.parent(child),Syntax.id(Traversal.declaration(parent))),Traversal.depth(parent),Traversal.depth(child))

def ParentFacts(+ast: Traversal.AST) -> Data:
  All(Traversal.Located,d => All(Traversal.Located,p => ParentCell(d,p),Traversal.ast_entries(ast)),Traversal.ast_entries(ast))

# [proof->req~clafer-input-wellformedness~1]
def parent_lower(+ast: Traversal.AST,+d: Occurrence.At(ast),+p: Occurrence.At(ast),
    facts: ParentFacts(ast),edge: Occurrence.Parent(ast,p,d)) -> Order.LE(1n+Occurrence.depth(ast,p),Occurrence.depth(ast,d)):
  guard_use(matches(Occurrence.parent(ast,d),Occurrence.id(ast,p)),Occurrence.depth(ast,p),Occurrence.depth(ast,d),
    matches_complete(Occurrence.parent(ast,d),Occurrence.id(ast,p),edge))(
    get(Traversal.Located,Traversal.ast_entries(ast),p => ParentCell(Occurrence.entry(ast,d),p),p,
      get(Traversal.Located,Traversal.ast_entries(ast),d => All(Traversal.Located,p => ParentCell(d,p),Traversal.ast_entries(ast)),d,facts)))

def SuperCell(+table: List<&2,Rank.Entry>,+child: Traversal.Located,+super: Traversal.Located) -> Data:
  Guard(matches(Syntax.super(Traversal.declaration(child)),Syntax.id(Traversal.declaration(super))),
    Rank.value(table,Syntax.id(Traversal.declaration(super))),Rank.value(table,Syntax.id(Traversal.declaration(child))))

def SuperFacts(+ast: Traversal.AST,+table: List<&2,Rank.Entry>) -> Data:
  All(Traversal.Located,d => All(Traversal.Located,s => SuperCell(table,d,s),Traversal.ast_entries(ast)),Traversal.ast_entries(ast))

# [proof->req~clafer-input-wellformedness~1]
def super_lower(+ast: Traversal.AST,+table: List<&2,Rank.Entry>,+d: Occurrence.At(ast),+s: Occurrence.At(ast),
    facts: SuperFacts(ast,table),edge: Occurrence.Super(ast,s,d)) -> Order.LE(1n+Rank.value(table,Occurrence.id(ast,s)),Rank.value(table,Occurrence.id(ast,d))):
  guard_use(matches(Syntax.super(Occurrence.declaration(ast,d)),Occurrence.id(ast,s)),Rank.value(table,Occurrence.id(ast,s)),Rank.value(table,Occurrence.id(ast,d)),
    matches_complete(Syntax.super(Occurrence.declaration(ast,d)),Occurrence.id(ast,s),edge))(
    get(Traversal.Located,Traversal.ast_entries(ast),s => SuperCell(table,Occurrence.entry(ast,d),s),s,
      get(Traversal.Located,Traversal.ast_entries(ast),d => All(Traversal.Located,s => SuperCell(table,d,s),Traversal.ast_entries(ast)),d,facts)))

# Single-cell introduction and elimination expose the exact guarded implication.
def guard_make(+flag: Bool,-smaller: Nat,-larger: Nat,
    proof: {flag == True{} : Bool} -> Order.LE(1n+smaller,larger)) -> Guard(flag,smaller,larger):
  match flag:
    case False{}: Unit{}
    case True{}: proof({==})

# [proof->req~clafer-input-wellformedness~1]
def parent_cell(+child: Traversal.Located,+parent: Traversal.Located,
    proof: {Traversal.parent(child) == Some{Syntax.id(Traversal.declaration(parent))} : Maybe<&2,Context.DeclId>} ->
      Order.LE(1n+Traversal.depth(parent),Traversal.depth(child))) -> ParentCell(child,parent):
  guard_make(matches(Traversal.parent(child),Syntax.id(Traversal.declaration(parent))),Traversal.depth(parent),Traversal.depth(child),
    same => proof(matches_sound(Traversal.parent(child),Syntax.id(Traversal.declaration(parent)),same)))

# [proof->req~clafer-input-wellformedness~1]
def super_cell(+table: List<&2,Rank.Entry>,+child: Traversal.Located,+super: Traversal.Located,
    proof: {Syntax.super(Traversal.declaration(child)) == Some{Syntax.id(Traversal.declaration(super))} : Maybe<&2,Context.DeclId>} ->
      Order.LE(1n+Rank.value(table,Syntax.id(Traversal.declaration(super))),Rank.value(table,Syntax.id(Traversal.declaration(child))))) -> SuperCell(table,child,super):
  guard_make(matches(Syntax.super(Traversal.declaration(child)),Syntax.id(Traversal.declaration(super))),
    Rank.value(table,Syntax.id(Traversal.declaration(super))),Rank.value(table,Syntax.id(Traversal.declaration(child))),
    same => proof(matches_sound(Syntax.super(Traversal.declaration(child)),Syntax.id(Traversal.declaration(super)),same)))

type Ranked<-ast: Traversal.AST> is Data:
  Ranked{+table: List<&2,Rank.Entry>,+facts: SuperFacts(ast,table)}

def ranks(-ast: Traversal.AST,ranked: Ranked<ast>) -> List<&2,Rank.Entry>:
  match ranked:
    case Ranked{table,facts}: table

def ranking(-ast: Traversal.AST,ranked: Ranked<ast>) -> SuperFacts(ast,ranks(ast,ranked)):
  match ranked:
    case Ranked{table,facts}: facts
