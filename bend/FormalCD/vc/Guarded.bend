import Base
import ./Inherited.bend as Inherited
import ./Raw.bend as VC
import ../integer/Integer.bend as Z
import ../integer/Order.bend as Order
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/span/Span.bend as Raw

# Actual inherited values, original links, and uniqueness remain in the result.
# [impl->req~formalcd-vc-semantics~1]
type Compared<-D: Data, -E: Data, -C: Data, -B: Data, -HD: Data, -HE: Data, -V: Data,
  -display: Inherited.Code<D,C,B,HD,V>, -ecu: Inherited.Code<E,C,B,HE,V>, -d: D, -e: E> is Type:
  Compared{+display_integer: Z.Integer, +ecu_integer: Z.Integer,
    +display_witness: Inherited.Witness<D,C,B,HD,V,display,d,display_integer>,
    +ecu_witness: Inherited.Witness<E,C,B,HE,V,ecu,e,ecu_integer>,
    display_unique: Inherited.Unique(D,C,B,HD,V,display,d,display_integer),
    ecu_unique: Inherited.Unique(E,C,B,HE,V,ecu,e,ecu_integer),
    +order: Order.Leq(ecu_integer,display_integer)}

def Comparison(-D: Data, -E: Data, -C: Data, -B: Data, -S: Data, -HD: Data, -HE: Data, -V: Data,
  +q: Raw.Code<D,E,S>, +display: Inherited.Code<D,C,B,HD,V>, +ecu: Inherited.Code<E,C,B,HE,V>) -> Type:
  @+d: D -> @+e: E -> Raw.Red(D,E,S,q,d,e) -> Compared<D,E,C,B,HD,HE,V,display,ecu,d,e>

def forward_at(-D: Data, -E: Data, -C: Data, -B: Data, -S: Data, -HD: Data, -HE: Data, -V: Data,
  +q: Raw.Code<D,E,S>, +display: Inherited.Code<D,C,B,HD,V>, +ecu: Inherited.Code<E,C,B,HE,V>, +d: D, +e: E,
  comparison: VC.LinkComparison(D,E,C,B,S,HD,HE,V,q,display,ecu),
  dv: Inherited.Value<D,C,B,HD,V,display,d>, ev: Inherited.Value<E,C,B,HE,V,ecu,e>, red: Raw.Red(D,E,S,q,d,e)) -> Compared<D,E,C,B,HD,HE,V,display,ecu,d,e>:
  match q:
    case Raw.Code{Fn.Code{source},Fn.Code{target}}:
      match dv ev:
        case Inherited.Value{nd,dw,du} Inherited.Value{ne,ew,eu}:
          match red:
            case (s,(sd,se)):
              +s: S = s
              Compared{nd,ne,dw,ew,du,eu,comparison(s,nd,ne,
                Inherited.cast_source(D,C,B,HD,V,display,d,source(s),Equal.sym(D,source(s),d,sd),nd,dw),
                Inherited.cast_source(E,C,B,HE,V,ecu,e,target(s),Equal.sym(E,target(s),e,se),ne,ew))}

# [proof->req~formalcd-vc-semantics~1]
def forward(-D: Data, -E: Data, -C: Data, -B: Data, -S: Data, -HD: Data, -HE: Data, -V: Data,
  +q: Raw.Code<D,E,S>, +display: Inherited.Code<D,C,B,HD,V>, +ecu: Inherited.Code<E,C,B,HE,V>,
  display_values: Inherited.Values(D,C,B,HD,V,display), ecu_values: Inherited.Values(E,C,B,HE,V,ecu),
  comparison: VC.LinkComparison(D,E,C,B,S,HD,HE,V,q,display,ecu)) -> Comparison(D,E,C,B,S,HD,HE,V,q,display,ecu):
  d => e => red => forward_at(D,E,C,B,S,HD,HE,V,q,display,ecu,d,e,comparison,display_values(d),ecu_values(e),red)

def order_right(-e: Z.Integer, -a: Z.Integer, -b: Z.Integer, same: {a == b : Z.Integer}, order: Order.Leq(e,a)) -> Order.Leq(e,b):
  %same : Order.Leq(e,_)
  order

def order_left(-d: Z.Integer, -a: Z.Integer, -b: Z.Integer, same: {a == b : Z.Integer}, order: Order.Leq(a,d)) -> Order.Leq(b,d):
  %same : Order.Leq(_,d)
  order

def order_transport(-nd: Z.Integer, -ne: Z.Integer, -d: Z.Integer, -e: Z.Integer,
  dsame: {nd == d : Z.Integer}, esame: {ne == e : Z.Integer}, order: Order.Leq(e,d)) -> Order.Leq(ne,nd):
  order_left(nd,e,ne,Equal.sym(Z.Integer,ne,e,esame),order_right(e,d,nd,Equal.sym(Z.Integer,nd,d,dsame),order))

def backward_result(-D: Data, -E: Data, -C: Data, -B: Data, -S: Data, -HD: Data, -HE: Data, -V: Data,
  +q: Raw.Code<D,E,S>, +display: Inherited.Code<D,C,B,HD,V>, +ecu: Inherited.Code<E,C,B,HE,V>,
  -s: S, +nd: Z.Integer, +ne: Z.Integer, -d: D, -e: E,
  dsame: Fn.At(S,D,Raw.source(D,E,S,q),s,d), esame: Fn.At(S,E,Raw.target(D,E,S,q),s,e),
  dw: Inherited.Witness<D,C,B,HD,V,display,d,nd>, ew: Inherited.Witness<E,C,B,HE,V,ecu,e,ne>,
  result: Compared<D,E,C,B,HD,HE,V,display,ecu,d,e>) -> Order.Leq(ne,nd):
  match result:
    case Compared{dv,ev,dw0,ew0,du,eu,order}:
      order_transport(nd,ne,dv,ev,du(nd,dw),eu(ne,ew),order)

def DisplayAt(-D: Data, -E: Data, -C: Data, -B: Data, -S: Data, -H: Data, -V: Data,
  q: Raw.Code<D,E,S>, -display: Inherited.Code<D,C,B,H,V>, -s: S, -n: Z.Integer) -> Data:
  match q:
    case Raw.Code{Fn.Code{source},target}: Inherited.Witness<D,C,B,H,V,display,source(s),n>

def ECUAt(-D: Data, -E: Data, -C: Data, -B: Data, -S: Data, -H: Data, -V: Data,
  q: Raw.Code<D,E,S>, -ecu: Inherited.Code<E,C,B,H,V>, -s: S, -n: Z.Integer) -> Data:
  match q:
    case Raw.Code{source,Fn.Code{target}}: Inherited.Witness<E,C,B,H,V,ecu,target(s),n>

def backward_at(-D: Data, -E: Data, -C: Data, -B: Data, -S: Data, -HD: Data, -HE: Data, -V: Data,
  +q: Raw.Code<D,E,S>, +display: Inherited.Code<D,C,B,HD,V>, +ecu: Inherited.Code<E,C,B,HE,V>,
  +s: S, +nd: Z.Integer, +ne: Z.Integer,
  comparison: Comparison(D,E,C,B,S,HD,HE,V,q,display,ecu),
  dw: DisplayAt(D,E,C,B,S,HD,V,q,display,s,nd),
  ew: ECUAt(D,E,C,B,S,HE,V,q,ecu,s,ne),
  source: Fn.RealizationAt(S,D,Raw.source(D,E,S,q),s), target: Fn.RealizationAt(S,E,Raw.target(D,E,S,q),s)) -> Order.Leq(ne,nd):
  match q:
    case Raw.Code{Fn.Code{source_fn},Fn.Code{target_fn}}:
      match source:
        case (d,dsame):
          match target:
            case (e,esame):
              +d: D = d
              +dsame: {d == source_fn(s) : D} = dsame
              +e: E = e
              +esame: {e == target_fn(s) : E} = esame
              backward_result(D,E,C,B,S,HD,HE,V,q,display,ecu,s,nd,ne,d,e,dsame,esame,
                Inherited.cast_source(D,C,B,HD,V,display,source_fn(s),d,Equal.sym(D,d,source_fn(s),dsame),nd,dw),
                Inherited.cast_source(E,C,B,HE,V,ecu,target_fn(s),e,Equal.sym(E,e,target_fn(s),esame),ne,ew),
                comparison(d,e,(s,(Equal.sym(D,d,source_fn(s),dsame),Equal.sym(E,e,target_fn(s),esame)))))

# [proof->req~formalcd-vc-semantics~1]
def backward(-D: Data, -E: Data, -C: Data, -B: Data, -S: Data, -HD: Data, -HE: Data, -V: Data,
  +q: Raw.Code<D,E,S>, +display: Inherited.Code<D,C,B,HD,V>, +ecu: Inherited.Code<E,C,B,HE,V>,
  valid: Raw.Valid(D,E,S,q), comparison: Comparison(D,E,C,B,S,HD,HE,V,q,display,ecu)) -> VC.LinkComparison(D,E,C,B,S,HD,HE,V,q,display,ecu):
  match q:
    case Raw.Code{Fn.Code{source_fn},Fn.Code{target_fn}}:
      match valid:
        case (source,target):
          s => nd => ne => dw => ew => backward_at(D,E,C,B,S,HD,HE,V,q,display,ecu,s,nd,ne,comparison,dw,ew,source(s),target(s))
