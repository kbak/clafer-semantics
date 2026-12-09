import Base
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ../pushout/Bank.bend as Bank
import ../pushout/Union.bend as Union

# Formula translation respects the supplied factorization on all arguments.
# A live original binding evaluates each argument needed by the pointwise law.
# [proof->req~formula-translation~1]
def factor_transport(-A: Data, -R: Data, -V: Data, -E: Data, -U: Data, -G: Data, -Z: Data, -H: Data,
                        +original: Graph.Code<A,R,V,E>, +binding: Graph.Code<A,R,U,G>,
                        +leg: Graph.Code<V,E,U,G>, +destination: Graph.Code<V,E,Z,H>, +mediator: Graph.Code<U,G,Z,H>,
                        live: Graph.Realizes(A,R,V,E,original),
                        factor: Graph.Same(V,E,Z,H,Graph.compose(V,E,U,G,Z,H,leg,mediator),destination),
                        same: Graph.Same(A,R,U,G,Graph.compose(A,R,V,E,U,G,original,leg),binding)) ->
    Graph.Same(A,R,Z,H,Graph.compose(A,R,V,E,Z,H,original,destination),Graph.compose(A,R,U,G,Z,H,binding,mediator)):
  match original leg destination mediator:
    case Graph.Code{Fn.Code{ov},Fn.Code{oe}} Graph.Code{Fn.Code{lv},Fn.Code{le}} Graph.Code{Fn.Code{dv},Fn.Code{de}} Graph.Code{Fn.Code{mv},Fn.Code{me}}:
      Graph.trans(A,R,Z,H,Graph.compose(A,R,V,E,Z,H,original,destination),
        Graph.compose(A,R,U,G,Z,H,Graph.compose(A,R,V,E,U,G,original,leg),mediator),Graph.compose(A,R,U,G,Z,H,binding,mediator),
        Graph.sym(A,R,Z,H,Graph.compose(A,R,U,G,Z,H,Graph.compose(A,R,V,E,U,G,original,leg),mediator),Graph.compose(A,R,V,E,Z,H,original,destination),
          Graph.compose_cong(A,R,V,E,Z,H,original,original,Graph.compose(V,E,U,G,Z,H,leg,mediator),destination,live,Graph.refl(A,R,V,E,original),factor)),
        Graph.post_cong(A,R,U,G,Z,H,Graph.compose(A,R,V,E,U,G,original,leg),binding,mediator,same))

def member_of_declared(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
                         -Z: Data, -H: Data, -target: Graph.Shape<Z,H>,
                         -Q: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type, -p: S, -b: Graph.Code<A(p),R(p),Z,H>,
                         declared: Diagram.Declared(S,A,R,arity,Z,H,target,Q,p,b)) -> Q(p,b):
  match declared:
    case (valid,member):
      member

# Each source image is preserved separately. The target declaration predicate
# is arbitrary and only uses the existing full-binding extensionality contract.
# [proof->req~dpgraph-pushout-universal~1]
def image(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
             -V: Data, -E: Data, -U: Data, -G: Data, -Z: Data, -H: Data, -J: @p: S -> Data,
             +source: Graph.Shape<V,E>, +point: Graph.Shape<U,G>, +target: Graph.Shape<Z,H>,
             +bank: Bank.Code<S,A,R,V,E,J>, +leg: Graph.Code<V,E,U,G>,
             +destination: Graph.Code<V,E,Z,H>, +mediator: Graph.Code<U,G,Z,H>,
             -Q: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type,
             signature: Diagram.Signature<S,A,R,arity>,
             bank_declared: Bank.Valid(S,A,R,arity,V,E,J,source,bank), bank_realized: Bank.Valid(S,A,R,arity,V,E,J,source,bank),
             mediator_valid: Graph.Valid(U,G,Z,H,point,target,mediator),
             factor: Graph.Same(V,E,Z,H,Graph.compose(V,E,U,G,Z,H,leg,mediator),destination),
             preserves: @+p: S -> @+b: Graph.Code<A(p),R(p),V,E> ->
               Diagram.Declared(S,A,R,arity,V,E,source,Bank.Member(S,A,R,V,E,J,bank),p,b) ->
               Diagram.Declared(S,A,R,arity,Z,H,target,Q,p,Graph.compose(A(p),R(p),V,E,Z,H,b,destination)),
             respects: Diagram.Extensional(S,A,R,Z,H,Q), +p: S, +b: Graph.Code<A(p),R(p),U,G>,
             valid: Graph.Valid(A(p),R(p),U,G,arity(p),point,b),
             member: Bank.Member(S,A,R,U,G,J,Bank.translate(S,A,R,V,E,U,G,J,bank,leg),p,b)) ->
    Diagram.Declared(S,A,R,arity,Z,H,target,Q,p,Graph.compose(A(p),R(p),U,G,Z,H,b,mediator)):
  match bank leg:
    case Bank.Code{bv,be} Graph.Code{Fn.Code{lv},Fn.Code{le}}:
      match signature:
        case Diagram.Signature{arities}:
          match member:
            case (+i,same):
              (Bank.compose_at(A(p),R(p),U,G,Z,H,arity(p),point,target,b,mediator,arities(p),valid,mediator_valid),
                respects(p,Graph.compose(A(p),R(p),V,E,Z,H,Bank.binding(S,A,R,V,E,J,bank,p,i),destination),Graph.compose(A(p),R(p),U,G,Z,H,b,mediator),
                  factor_transport(A(p),R(p),V,E,U,G,Z,H,Bank.binding(S,A,R,V,E,J,bank,p,i),b,leg,destination,mediator,
                    Graph.realizes(A(p),R(p),V,E,arity(p),source,Bank.binding(S,A,R,V,E,J,bank,p,i),bank_realized(p,i)),factor,same),
                  member_of_declared(S,A,R,arity,Z,H,target,Q,p,Graph.compose(A(p),R(p),V,E,Z,H,Bank.binding(S,A,R,V,E,J,bank,p,i),destination),
                    preserves(p,Bank.binding(S,A,R,V,E,J,bank,p,i),Bank.declared(S,A,R,arity,V,E,J,source,bank,bank_declared,p,i)))))
