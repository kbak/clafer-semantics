import Base
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/referent/Endpoint.bend as Endpoint

# Actual selected occurrences and their used identities are retained together.
type At<-A: Data, -B: Data, -H: Data, -image: Image.Code<A,B,H>, -h: H> is Data:
  At{+value: A, +exact: Endpoint.ValueAt(H,A,Image.representative(A,B,H,image),h,value),
     +label: Image.EqAt(A,H,Image.label(A,B,H,image),value,h)}

def finish(-A: Data, -B: Data, -H: Data, +image: Image.Code<A,B,H>, -h: H,
           section: Image.SectionAt(A,B,H,image,h), result: Fn.RealizationAt(H,A,Image.representative(A,B,H,image),h)) -> At<A,B,H,image,h>:
  match image:
    case Image.Code{Fn.Code{labels},embed,Fn.Code{rep}}:
      match result:
        case (a,eq):
          +a: A = a
          +eq: {a == rep(h) : A} = eq
          At{a,eq,Equal.trans(H,labels(a),labels(rep(h)),h,Equal.cong(A,H,labels,a,rep(h),eq),section)}

# [proof->req~formalcd-referent-descent~1]
def pick(-A: Data, -B: Data, -H: Data, +f: Fn.Code<A,B>, +image: Image.Code<A,B,H>,
         valid: Image.Valid<A,B,H,f,image>, +h: H) -> At<A,B,H,image,h>:
  match valid:
    case Image.Valid{labels,referents,representatives,factor,injective,section}:
      finish(A,B,H,image,h,section(h),representatives(h))

# Equality elimination only; no equality of certificates or function extensionality.
def transport(-A: Data, -P: A -> Type, -x: A, -y: A, equation: {x == y : A}, value: P(x)) -> P(y):
  %equation : P(_)
  value

# Source rules are applied to an actual live representative, then transported.
def rule_at(-A: Data, -H: Data, -r: H -> A, -P: A -> Type, -Q: A -> Type,
            rule: @+a: A -> P(a) -> Q(a), -h: H,
            result: &a: A -> {a == r(h) : A}, given: P(r(h))) -> Q(r(h)):
  match result:
    case (a,eq):
      +a: A = a
      +eq: {a == r(h) : A} = eq
      transport(A,Q,a,r(h),eq,rule(a,transport(A,P,r(h),a,Equal.sym(A,a,r(h),eq),given)))
