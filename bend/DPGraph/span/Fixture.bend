import Base
import ../semantic/Function.bend as Fn
import ../semantic/Fixture.bend as GraphFixture
import ./Span.bend as Span
import ./Iso.bend as Iso

def parallel(-L: Data) -> Span.Code<Bool,Bool,L>:
  Span.Code{Fn.Code{x => False{}},Fn.Code{x => True{}}}

def parallel_span(-L: Data) -> Span.Span<Bool,Bool,L>:
  Span.Span{parallel(L),(x => (False{},{==}),x => (True{},{==}))}

def bool_involution(x: Bool) -> {Bool.not(Bool.not(x)) == x : Bool}:
  match x:
    case False{}:
      {==}
    case True{}:
      {==}

# A relabeling preserves the two links, although their endpoints coincide.
# [proof->req~span-examples~1]
def swap() -> Iso.Iso<Bool,Bool,Bool,Bool,parallel(Bool),parallel(Bool)>:
  Iso.Iso{Fn.Code{Bool.not},Fn.Code{Bool.not},
    x => (Bool.not(x),({==},(bool_involution(x),({==},{==})))),
    x => (Bool.not(x),({==},(bool_involution(x),({==},{==}))))}

def twice() -> Iso.Iso<Bool,Bool,Bool,Bool,parallel(Bool),parallel(Bool)>:
  Iso.trans(Bool,Bool,Bool,Bool,Bool,parallel(Bool),parallel(Bool),parallel(Bool),swap(),swap())

def read_point(-L: Data, -K: Data, +f: Fn.Code<L,K>, +g: Fn.Code<K,L>, -x: L,
               image: Iso.Point(Bool,Bool,L,K,parallel(L),parallel(K),f,g,x)) -> K:
  match f g:
    case Fn.Code{ff} Fn.Code{gg}:
      match image:
        case (y,proof):
          y

def observe(-L: Data, -K: Data, e: Iso.Iso<Bool,Bool,L,K,parallel(L),parallel(K)>, +x: L) -> K:
  match e:
    case Iso.Iso{f,g,forth,back}:
      read_point(L,K,f,g,x,forth(x))

# Unlike a relabeling, this map forgets which parallel link was supplied.
def collapse() -> Fn.Code<Bool,Unit>:
  Fn.Code{x => Unit{}}

def parallel_red(+x: Bool) -> Span.Red(Bool,Bool,Bool,parallel(Bool),False{},True{}):
  (x,({==},{==}))

def unit_endpoint(x: Unit) -> {x == Unit{} : Unit}:
  match x:
    case Unit{}:
      {==}

def not_self(+x: Bool, eq: {x == Bool.not(x) : Bool}) -> Empty:
  match x:
    case False{}:
      GraphFixture.false_true(eq)
    case True{}:
      GraphFixture.false_true(Equal.sym(Bool,True{},False{},eq))

def no_singleton_finish(-f: Bool -> Unit, -g: Unit -> Bool, +b: Bool, hb: {b == g(Unit{}) : Bool},
                        image: Iso.Point(Bool,Bool,Bool,Unit,parallel(Bool),parallel(Unit),Fn.Code{f},Fn.Code{g},Bool.not(b))) -> Empty:
  match image:
    case (u,(hu,(iu,ends))):
      not_self(b,Equal.trans(Bool,b,g(Unit{}),Bool.not(b),hb,
        Equal.trans(Bool,g(Unit{}),g(u),Bool.not(b),Equal.cong(Unit,Bool,g,Unit{},u,Equal.sym(Unit,u,Unit{},unit_endpoint(u))),iu)))

def no_singleton_step(-f: Bool -> Unit, -g: Unit -> Bool,
                      forth: @+x: Bool -> Iso.Point(Bool,Bool,Bool,Unit,parallel(Bool),parallel(Unit),Fn.Code{f},Fn.Code{g},x),
                      image: Iso.Point(Bool,Bool,Unit,Bool,parallel(Unit),parallel(Bool),Fn.Code{g},Fn.Code{f},Unit{})) -> Empty:
  match image:
    case (b,(hb,rest)):
      +value: Bool = b
      no_singleton_finish(f,g,value,hb,forth(Bool.not(value)))

# [proof->req~span-examples~1]
def no_singleton(e: Iso.Iso<Bool,Bool,Bool,Unit,parallel(Bool),parallel(Unit)>) -> Empty:
  match e:
    case Iso.Iso{Fn.Code{f},Fn.Code{g},forth,back}:
      no_singleton_step(f,g,forth,back(Unit{}))

def empty_red(red: Span.Red(Bool,Bool,Empty,parallel(Empty),False{},True{})) -> Empty:
  match red:
    case (x,ends):
      x

# Well-typed mutation replaces the relabeling with an endpoint-preserving collapse.
def candidate(x: Bool) -> Bool:
  Bool.not(x)

def candidate_total() -> Fn.Realizes(Bool,Bool,Fn.Code{candidate}):
  x => (candidate(x),{==})

def candidate_endpoints(+x: Bool) ->
    Span.Endpoints(Bool,Bool,Bool,Bool,parallel(Bool),parallel(Bool),x,candidate(x)):
  ({==},{==})

def main() -> List<&2,Nat>:
  [GraphFixture.bool_tag(candidate(False{})),GraphFixture.bool_tag(candidate(True{})),
   GraphFixture.bool_tag(observe(Bool,Bool,swap(),False{})),
   GraphFixture.bool_tag(observe(Bool,Bool,twice(),True{})),
   observe(Nat,Nat,Iso.refl(Bool,Bool,Nat,parallel(Nat)),5n)]
