import Base
import ../semantic/Graph.bend as Graph
import ./Carrier.bend as Carrier

# The pushout of f : X -> V and identity_X has point V, with legs
# identity_V and f. This explicitly constructs the supplied property for any f,
# including noninjective maps and infinite carriers.
def right_factor(-X: Data, -Y: Data, -V: Data, -E: Data, -Z: Data, -H: Data,
                    +f: Graph.Code<X,Y,V,E>, +left: Graph.Code<V,E,Z,H>, +right: Graph.Code<X,Y,Z,H>,
                    compatible: Graph.Same(X,Y,Z,H,Graph.compose(X,Y,V,E,Z,H,f,left),Graph.compose(X,Y,X,Y,Z,H,Graph.identity(X,Y),right))) ->
    Graph.Same(X,Y,Z,H,Graph.compose(X,Y,V,E,Z,H,f,left),right):
  Graph.trans(X,Y,Z,H,Graph.compose(X,Y,V,E,Z,H,f,left),Graph.compose(X,Y,X,Y,Z,H,Graph.identity(X,Y),right),right,compatible,Graph.identity_left(X,Y,Z,H,right))

# [proof->req~dpgraph-pushout-universal~1]
def unique(-V: Data, -E: Data, -Z: Data, -H: Data, +candidate: Graph.Code<V,E,Z,H>, +mediator: Graph.Code<V,E,Z,H>,
              factor: Graph.Same(V,E,Z,H,Graph.compose(V,E,V,E,Z,H,Graph.identity(V,E),candidate),mediator)) -> Graph.Same(V,E,Z,H,candidate,mediator):
  Graph.trans(V,E,Z,H,candidate,Graph.compose(V,E,V,E,Z,H,Graph.identity(V,E),candidate),mediator,
    Graph.sym(V,E,Z,H,Graph.compose(V,E,V,E,Z,H,Graph.identity(V,E),candidate),candidate,Graph.identity_left(V,E,Z,H,candidate)),factor)

# The right target may be a different description; its supplied full equality
# is used once per requested factorization proof, never duplicated.
# [proof->req~dpgraph-pushout-universal~1]
def mediation(-X: Data, -Y: Data, -V: Data, -E: Data, -Z: Data, -H: Data,
                 +source: Graph.Shape<X,Y>, +point: Graph.Shape<V,E>, +target: Graph.Shape<Z,H>,
                 +f: Graph.Code<X,Y,V,E>, +left: Graph.Code<V,E,Z,H>, +right: Graph.Code<X,Y,Z,H>,
                 left_valid: Graph.Valid(V,E,Z,H,point,target,left) & Graph.Valid(V,E,Z,H,point,target,left),
                 right_valid: Graph.Valid(X,Y,Z,H,source,target,right) & Graph.Valid(X,Y,Z,H,source,target,right),
                 compatible: Graph.Same(X,Y,Z,H,Graph.compose(X,Y,V,E,Z,H,f,left),Graph.compose(X,Y,X,Y,Z,H,Graph.identity(X,Y),right)) &
                   Graph.Same(X,Y,Z,H,Graph.compose(X,Y,V,E,Z,H,f,left),Graph.compose(X,Y,X,Y,Z,H,Graph.identity(X,Y),right))) ->
    Carrier.Mediation<V,E,X,Y,V,E,Z,H,point,target,Graph.identity(V,E),f,left,right>:
  match left_valid:
    case (retained,translated):
      match compatible:
        case (first,second):
          Carrier.Mediation{left,retained,translated,Graph.identity_left(V,E,Z,H,left),right_factor(X,Y,V,E,Z,H,f,left,right,first),
            Graph.identity_left(V,E,Z,H,left),right_factor(X,Y,V,E,Z,H,f,left,right,second),
            candidate => valid => lf => rf => unique(V,E,Z,H,candidate,left,lf)}

# [proof->req~dpgraph-pushout-universal~1]
def universal(-X: Data, -Y: Data, -V: Data, -E: Data, +source: Graph.Shape<X,Y>, +point: Graph.Shape<V,E>,
                 +f: Graph.Code<X,Y,V,E>, endpoints: Graph.ShapeValid(V,E,point), valid: Graph.Valid(X,Y,V,E,source,point,f)) ->
    Carrier.Universal<X,Y,V,E,X,Y,V,E,point,source,point,f,Graph.identity(X,Y),Graph.identity(V,E),f>:
  Carrier.Universal{endpoints,Graph.valid_identity(V,E,point),valid,
    Graph.trans(X,Y,V,E,Graph.compose(X,Y,V,E,V,E,f,Graph.identity(V,E)),f,Graph.compose(X,Y,X,Y,V,E,Graph.identity(X,Y),f),
      Graph.identity_right(X,Y,V,E,f),Graph.sym(X,Y,V,E,Graph.compose(X,Y,X,Y,V,E,Graph.identity(X,Y),f),f,Graph.identity_left(X,Y,V,E,f))),
    Z => H => target => target_valid => left => right => lv => rv => same => mediation(X,Y,V,E,Z,H,source,point,target,f,left,right,lv,rv,same)}
