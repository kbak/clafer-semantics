import Base
import ../mcs_formulas/Code.bend as BankCode
import ../mcs_formulas/Bank.bend as Bank
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../FormalCD/vocabulary/FormulaEquality.bend as Equality
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/pushout/Bank.bend as BindingBank

# SoSyM B.4 Definitions 8–10: postcompose both full binding actions at the
# same symbol. Original bank identities and owners are retained even on collision.
# [impl->req~clafer-gluing-declarations~1]
def code(-C: Data,-V: Data,-E: Data,-F: Data,-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,-W: Data,-H: Data,
    bank: BankCode.Code<C,V,E,F,S,A,R>,+map: Graph.Code<V,E,W,H>) -> BankCode.Code<C,W,H,F,S,A,R>:
  match bank:
    case BankCode.Code{owners,formulas}:
      BankCode.Code{owners,id => Formula.translate(S,A,R,V,E,W,H,formulas(id),map)}

def along_symbol(-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,-V: Data,-E: Data,-W: Data,-H: Data,
    +p: S,-q: S,+path: {p == q : S},+binding: Graph.Code<A(p),R(p),V,E>,+map: Graph.Code<V,E,W,H>) ->
    @+other: Graph.Code<A(q),R(q),V,E> -> Graph.Same(A(q),R(q),V,E,Formula.cast(S,A,R,V,E,p,q,path,binding),other) ->
    Formula.Same(S,A,R,W,H,Formula.translate(S,A,R,V,E,W,H,Formula.Formula{p,binding},map),Formula.translate(S,A,R,V,E,W,H,Formula.Formula{q,other},map)):
  %h@path : @+other: Graph.Code<A(_),R(_),V,E> -> Graph.Same(A(_),R(_),V,E,Formula.cast(S,A,R,V,E,p,_,h,binding),other) ->
    Formula.Same(S,A,R,W,H,Formula.translate(S,A,R,V,E,W,H,Formula.Formula{p,binding},map),Formula.translate(S,A,R,V,E,W,H,Formula.Formula{_,other},map))
  other => same => ({==},Graph.post_cong(A(p),R(p),V,E,W,H,binding,other,map,same))

# One full equality certificate is enough; no duplicate callback protocol.
# [proof->req~clafer-gluing-declarations~1]
def same(-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,-V: Data,-E: Data,-W: Data,-H: Data,
    +first: Formula.Code<S,A,R,V,E>,+second: Formula.Code<S,A,R,V,E>,+map: Graph.Code<V,E,W,H>,equal: Formula.Same(S,A,R,V,E,first,second)) ->
    Formula.Same(S,A,R,W,H,Formula.translate(S,A,R,V,E,W,H,first,map),Formula.translate(S,A,R,V,E,W,H,second,map)):
  match first second:
    case Formula.Formula{p,binding} Formula.Formula{q,other}:
      match equal:
        case (+path,bindings): along_symbol(S,A,R,V,E,W,H,p,q,path,binding,map,other,bindings)

# [proof->req~clafer-gluing-declarations~1]
def contains(-C: Data,-V: Data,-E: Data,-F: Data,-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,-W: Data,-H: Data,
    +bank: BankCode.Code<C,V,E,F,S,A,R>,+map: Graph.Code<V,E,W,H>,+p: S,+binding: Graph.Code<A(p),R(p),V,E>,
    member: BankCode.Member(C,V,E,F,S,A,R,bank,p,binding)) ->
    BankCode.Member(C,W,H,F,S,A,R,code(C,V,E,F,S,A,R,W,H,bank,map),p,Graph.compose(A(p),R(p),V,E,W,H,binding,map)):
  match bank:
    case BankCode.Code{owners,formulas}:
      match member:
        case (id,(+actual,(observed,equal))):
          (id,(Formula.translate(S,A,R,V,E,W,H,actual,map),
            (Equal.cong(Formula.Code<S,A,R,V,E>,Formula.Code<S,A,R,W,H>,f => Formula.translate(S,A,R,V,E,W,H,f,map),actual,formulas(id),observed),
             same(S,A,R,V,E,W,H,actual,Formula.Formula{p,binding},map,equal))))

# The explicit source observation belongs to the same fixed bank function.
# [proof->req~clafer-gluing-declarations~1]
def observed(-C: Data,-V: Data,-E: Data,-F: Data,-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,-W: Data,-H: Data,
    +bank: BankCode.Code<C,V,E,F,S,A,R>,+map: Graph.Code<V,E,W,H>,+id: F,+actual: Formula.Code<S,A,R,V,E>,
    value: Fn.At(F,Formula.Code<S,A,R,V,E>,BankCode.formulas(C,V,E,F,S,A,R,bank),id,actual)) ->
    Fn.At(F,Formula.Code<S,A,R,W,H>,BankCode.formulas(C,W,H,F,S,A,R,code(C,V,E,F,S,A,R,W,H,bank,map)),id,Formula.translate(S,A,R,V,E,W,H,actual,map)):
  match bank:
    case BankCode.Code{owners,formulas}:
      Equal.cong(Formula.Code<S,A,R,V,E>,Formula.Code<S,A,R,W,H>,f => Formula.translate(S,A,R,V,E,W,H,f,map),actual,formulas(id),value)

# Incidence is required before the actual full formula can be certified.
# [proof->req~clafer-gluing-declarations~1]
def formula_valid(-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,-arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -V: Data,-E: Data,-W: Data,-H: Data,+source: Graph.Shape<V,E>,+target: Graph.Shape<W,H>,+map: Graph.Code<V,E,W,H>,
    signature: Diagram.Signature<S,A,R,arity>,valid_map: Graph.Valid(V,E,W,H,source,target,map),+formula: Formula.Code<S,A,R,V,E>,
    valid: Formula.Valid(S,A,R,arity,V,E,source,formula)) -> Formula.Valid(S,A,R,arity,W,H,target,Formula.translate(S,A,R,V,E,W,H,formula,map)):
  match signature formula:
    case Diagram.Signature{arities} Formula.Formula{p,binding}:
      BindingBank.compose_at(A(p),R(p),V,E,W,H,arity(p),source,target,binding,map,arities(p),valid,valid_map)

# [proof->req~clafer-gluing-declarations~1]
def preserves(-C: Data,-V: Data,-E: Data,-F: Data,-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,-arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -W: Data,-H: Data,+bank: BankCode.Code<C,V,E,F,S,A,R>,+source: Graph.Shape<V,E>,+target: Graph.Shape<W,H>,+map: Graph.Code<V,E,W,H>,
    signature: Diagram.Signature<S,A,R,arity>,valid_map: Graph.Valid(V,E,W,H,source,target,map),+p: S,+binding: Graph.Code<A(p),R(p),V,E>,
    declared: Diagram.Declared(S,A,R,arity,V,E,source,BankCode.Member(C,V,E,F,S,A,R,bank),p,binding)) ->
    Diagram.Declared(S,A,R,arity,W,H,target,BankCode.Member(C,W,H,F,S,A,R,code(C,V,E,F,S,A,R,W,H,bank,map)),p,Graph.compose(A(p),R(p),V,E,W,H,binding,map)):
  match declared:
    case (valid,member):
      (formula_valid(S,A,R,arity,V,E,W,H,source,target,map,signature,valid_map,Formula.Formula{p,binding},valid),contains(C,V,E,F,S,A,R,W,H,bank,map,p,binding,member))

# Two independent certificates concern precisely the same labeling map.
# [proof->req~clafer-gluing-declarations~1]
def hom(-C: Data,-V: Data,-E: Data,-F: Data,-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,-arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -W: Data,-H: Data,+bank: BankCode.Code<C,V,E,F,S,A,R>,+source: Graph.Shape<V,E>,+target: Graph.Shape<W,H>,+map: Graph.Code<V,E,W,H>,
    signature: Diagram.Signature<S,A,R,arity>,valid_map: Graph.Valid(V,E,W,H,source,target,map),preservation_map: Graph.Valid(V,E,W,H,source,target,map)) ->
    Diagram.Hom<S,A,R,arity,V,E,W,H,source,target,BankCode.Member(C,V,E,F,S,A,R,bank),BankCode.Member(C,W,H,F,S,A,R,code(C,V,E,F,S,A,R,W,H,bank,map))>:
  Diagram.Hom{map,valid_map,p => binding => declared => preserves(C,V,E,F,S,A,R,arity,W,H,bank,source,target,map,signature,preservation_map,p,binding,declared)}

# [proof->req~clafer-gluing-declarations~1]
def admit_at(-C: Data,-V: Data,-E: Data,-F: Data,-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,-arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -W: Data,-H: Data,+bank: BankCode.Code<C,V,E,F,S,A,R>,+source: Graph.Shape<V,E>,+target: Graph.Shape<W,H>,+map: Graph.Code<V,E,W,H>,
    signature: Diagram.Signature<S,A,R,arity>,valid_map: Graph.Valid(V,E,W,H,source,target,map),+id: F,value: Bank.At(C,V,E,F,S,A,R,arity,source,bank,id)) ->
    Bank.At(C,W,H,F,S,A,R,arity,target,code(C,V,E,F,S,A,R,W,H,bank,map),id):
  match value:
    case (+actual,(equal,valid)):
      (Formula.translate(S,A,R,V,E,W,H,actual,map),
        (observed(C,V,E,F,S,A,R,W,H,bank,map,id,actual,equal),formula_valid(S,A,R,arity,V,E,W,H,source,target,map,signature,valid_map,actual,valid)))

# [proof->req~clafer-gluing-declarations~1]
def admission(-C: Data,-V: Data,-E: Data,-F: Data,-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,-arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -W: Data,-H: Data,+bank: BankCode.Code<C,V,E,F,S,A,R>,+source: Graph.Shape<V,E>,+target: Graph.Shape<W,H>,+map: Graph.Code<V,E,W,H>,
    signature: Diagram.Signature<S,A,R,arity>,valid_map: Graph.Valid(V,E,W,H,source,target,map),admitted: Bank.Admission(C,V,E,F,S,A,R,arity,source,bank)) ->
    Bank.Admission(C,W,H,F,S,A,R,arity,target,code(C,V,E,F,S,A,R,W,H,bank,map)):
  id => admit_at(C,V,E,F,S,A,R,arity,W,H,bank,source,target,map,signature,valid_map,id,admitted(id))

# Exact image membership retains the actual original formula and its full
# translated binding. It does not assert that this original identity is unique.
# [impl->req~clafer-gluing-declarations~1]
type Preimage<-C: Data,-V: Data,-E: Data,-F: Data,-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,-W: Data,-H: Data,
    -bank: BankCode.Code<C,V,E,F,S,A,R>,-map: Graph.Code<V,E,W,H>,-query: Formula.Code<S,A,R,W,H>> is Type:
  Witness{+id: F,+original: Formula.Code<S,A,R,V,E>,observed: Fn.At(F,Formula.Code<S,A,R,V,E>,BankCode.formulas(C,V,E,F,S,A,R,bank),id,original),
    equal: Formula.Same(S,A,R,W,H,Formula.translate(S,A,R,V,E,W,H,original,map),query)}

# [proof->req~clafer-gluing-declarations~1]
def of_preimage(-C: Data,-V: Data,-E: Data,-F: Data,-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,-W: Data,-H: Data,
    +bank: BankCode.Code<C,V,E,F,S,A,R>,+map: Graph.Code<V,E,W,H>,+p: S,+binding: Graph.Code<A(p),R(p),W,H>,
    preimage: Preimage<C,V,E,F,S,A,R,W,H,bank,map,Formula.Formula{p,binding}>) ->
    BankCode.Member(C,W,H,F,S,A,R,code(C,V,E,F,S,A,R,W,H,bank,map),p,binding):
  match bank:
    case BankCode.Code{owners,formulas}:
      match preimage:
        case Witness{id,original,value,equal}:
          +original: Formula.Code<S,A,R,V,E> = original
          (id,(Formula.translate(S,A,R,V,E,W,H,original,map),
            (observed(C,V,E,F,S,A,R,W,H,BankCode.Code{owners,formulas},map,id,original,value),equal)))

def equal_formula(-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,-V: Data,-E: Data,+f: Formula.Code<S,A,R,V,E>,-g: Formula.Code<S,A,R,V,E>,equal: {f == g : Formula.Code<S,A,R,V,E>}) -> Formula.Same(S,A,R,V,E,f,g):
  %equal : Formula.Same(S,A,R,V,E,f,_)
  Formula.refl(S,A,R,V,E,f)

def recover(-F: Data,-X: Data,-Y: Data,-f: F -> X,-g: X -> Y,-id: F,-actual: Y,
    value: {actual == g(f(id)) : Y},original: &x: X -> {x == f(id) : X}) -> &x: X -> ({x == f(id) : X} & {g(x) == actual : Y}):
  match original:
    case (x,same):
      +x: X = x
      +same: {x == f(id) : X} = same
      (x,(same,Equal.trans(Y,g(x),g(f(id)),actual,Equal.cong(X,Y,g,x,f(id),same),Equal.sym(Y,actual,g(f(id)),value))))

def preimage_at(-C: Data,-V: Data,-E: Data,-F: Data,-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,-W: Data,-H: Data,
    +owners: Fn.Code<F,C>,-formulas: F -> Formula.Code<S,A,R,V,E>,+map: Graph.Code<V,E,W,H>,+p: S,+binding: Graph.Code<A(p),R(p),W,H>,+id: F,+actual: Formula.Code<S,A,R,W,H>,
    equal: Formula.Same(S,A,R,W,H,actual,Formula.Formula{p,binding}),
    original: &f: Formula.Code<S,A,R,V,E> -> ({f == formulas(id) : Formula.Code<S,A,R,V,E>} & {Formula.translate(S,A,R,V,E,W,H,f,map) == actual : Formula.Code<S,A,R,W,H>})) ->
    Preimage<C,V,E,F,S,A,R,W,H,BankCode.Code{owners,formulas},map,Formula.Formula{p,binding}>:
  match original:
    case (+f,(hf,translated)):
      Witness{id,f,hf,Equality.trans(S,A,R,W,H,Formula.translate(S,A,R,V,E,W,H,f,map),actual,Formula.Formula{p,binding},
        equal_formula(S,A,R,W,H,Formula.translate(S,A,R,V,E,W,H,f,map),actual,translated),equal)}

def preimage_selected(-C: Data,-V: Data,-E: Data,-F: Data,-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,-W: Data,-H: Data,
    +owners: Fn.Code<F,C>,-formulas: F -> Formula.Code<S,A,R,V,E>,+map: Graph.Code<V,E,W,H>,+p: S,+binding: Graph.Code<A(p),R(p),W,H>,+id: F,+actual: Formula.Code<S,A,R,W,H>,
    value: {actual == Formula.translate(S,A,R,V,E,W,H,formulas(id),map) : Formula.Code<S,A,R,W,H>},
    equal: Formula.Same(S,A,R,W,H,actual,Formula.Formula{p,binding}),original: Fn.Realizes(F,Formula.Code<S,A,R,V,E>,Fn.Code{formulas})) ->
    Preimage<C,V,E,F,S,A,R,W,H,BankCode.Code{owners,formulas},map,Formula.Formula{p,binding}>:
  preimage_at(C,V,E,F,S,A,R,W,H,owners,formulas,map,p,binding,id,actual,equal,
    recover(F,Formula.Code<S,A,R,V,E>,Formula.Code<S,A,R,W,H>,formulas,f => Formula.translate(S,A,R,V,E,W,H,f,map),id,actual,value,original(id)))

# Live source observations are the same typed bank's execution evidence. They
# recover an actual original witness, without choosing a convenient formula.
# [proof->req~clafer-gluing-declarations~1]
def to_preimage(-C: Data,-V: Data,-E: Data,-F: Data,-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,-W: Data,-H: Data,
    +bank: BankCode.Code<C,V,E,F,S,A,R>,+map: Graph.Code<V,E,W,H>,+p: S,+binding: Graph.Code<A(p),R(p),W,H>,
    original: Fn.Realizes(F,Formula.Code<S,A,R,V,E>,BankCode.formulas(C,V,E,F,S,A,R,bank)),
    member: BankCode.Member(C,W,H,F,S,A,R,code(C,V,E,F,S,A,R,W,H,bank,map),p,binding)) ->
    Preimage<C,V,E,F,S,A,R,W,H,bank,map,Formula.Formula{p,binding}>:
  match bank:
    case BankCode.Code{owners,formulas}:
      match member:
        case (id,(actual,(value,equal))):
          preimage_selected(C,V,E,F,S,A,R,W,H,owners,formulas,map,p,binding,id,actual,value,equal,original)

# Fixed action equations explicitly include isolated vertices and every repeated
# original arrow occurrence. The binding itself is never reduced to a bag.
# [proof->req~clafer-gluing-declarations~1]
def vertices(-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,-V: Data,-E: Data,-W: Data,-H: Data,+p: S,+binding: Graph.Code<A(p),R(p),V,E>,+map: Graph.Code<V,E,W,H>) ->
    Fn.Same(A(p),W,Graph.vertex_code(A(p),R(p),W,H,Formula.binding(S,A,R,W,H,Formula.translate(S,A,R,V,E,W,H,Formula.Formula{p,binding},map))),
      Fn.compose(A(p),V,W,Graph.vertex_code(A(p),R(p),V,E,binding),Graph.vertex_code(V,E,W,H,map))):
  match binding map:
    case Graph.Code{v,e} Graph.Code{lv,le}: Fn.refl(A(p),W,Fn.compose(A(p),V,W,v,lv))

# [proof->req~clafer-gluing-declarations~1]
def arrows(-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,-V: Data,-E: Data,-W: Data,-H: Data,+p: S,+binding: Graph.Code<A(p),R(p),V,E>,+map: Graph.Code<V,E,W,H>) ->
    Fn.Same(R(p),H,Graph.edge_code(A(p),R(p),W,H,Formula.binding(S,A,R,W,H,Formula.translate(S,A,R,V,E,W,H,Formula.Formula{p,binding},map))),
      Fn.compose(R(p),E,H,Graph.edge_code(A(p),R(p),V,E,binding),Graph.edge_code(V,E,W,H,map))):
  match binding map:
    case Graph.Code{v,e} Graph.Code{lv,le}: Fn.refl(R(p),H,Fn.compose(R(p),E,H,e,le))

# [proof->req~clafer-gluing-declarations~1]
def owners(-C: Data,-V: Data,-E: Data,-F: Data,-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,-W: Data,-H: Data,
    +bank: BankCode.Code<C,V,E,F,S,A,R>,+map: Graph.Code<V,E,W,H>) ->
    Fn.Same(F,C,BankCode.owners(C,W,H,F,S,A,R,code(C,V,E,F,S,A,R,W,H,bank,map)),BankCode.owners(C,V,E,F,S,A,R,bank)):
  match bank:
    case BankCode.Code{owner,formulas}: Fn.refl(F,C,owner)
