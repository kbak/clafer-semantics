import Base
import ./Spans.bend as Spans
import ./Construct.bend as Construct
import ./Actions.bend as Actions
import ./Functions.bend as Functions
import ./Predefined.bend as Predefined
import ./Arguments.bend as Arguments
import ../reification/Tags.bend as Tags
import ../reification/Extents.bend as Extents
import ../reification/Basic.bend as Basic
import ../reification/Classification.bend as Classification
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../metamodel/Shape.bend as Shape
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Binding

import ../../DPGraph/span/Span.bend as Raw
import ../reification/Subset.bend as Subset

# Literal ambient identity is stronger than equality after a renaming.
def Literal(-U: Data, +arrow: Arrow.Code<U>, -h: Arrow.Head(U,arrow)) -> Type:
  match arrow:
    case Arrow.Code{Vertex.Code{A,Fn.Code{a}},Vertex.Code{B,Fn.Code{b}},H,I,Raw.Code{Fn.Code{s},Fn.Code{t}},key}:
      {a(Vertex.unbox(A,s(Vertex.unbox(H,h)))) == b(Vertex.unbox(B,t(Vertex.unbox(H,h)))) : U}

# [proof->req~formalcd-metamodel-realization~1]
def class_identity(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +h: Arrow.Head(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.ClassIn{}))) -> Literal(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.ClassIn{}),h):
  {==}

# [proof->req~formalcd-metamodel-realization~1]
def map_identity(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +h: Arrow.Head(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.MapIn{}))) -> Literal(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.MapIn{}),h):
  {==}

# [proof->req~formalcd-metamodel-realization~1]
def inclusion_identity(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +h: Arrow.Head(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.InclIn{}))) -> Literal(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.InclIn{}),h):
  match metadata:
    case Metadata.Code{cn,mn,p,Fn.Code{mode}}: {==}

# [proof->req~formalcd-metamodel-realization~1]
def predefined_identity(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +h: Arrow.Head(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.PredefIn{}))) -> Literal(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.PredefIn{}),h):
  match metadata:
    case Metadata.Code{cn,mn,Fn.Code{p},mode}: {==}

# [proof->req~formalcd-metamodel-realization~1]
def singleton_identity(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +h: Arrow.Head(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.SingIn{}))) -> Literal(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.SingIn{}),h):
  match registry metadata:
    case Metadata.Registry{names,Fn.Code{k}} Metadata.Code{cn,mn,Fn.Code{p},mode}:
      match h:
        case Vertex.Box{Vertex.Box{Subset.Member{v,proof}}}: {==}

# [proof->req~formalcd-metamodel-realization~1]
def domain_identity(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +h: Arrow.Head(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.DomIn{}))) -> Literal(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.DomIn{}),h):
  match registry metadata:
    case Metadata.Registry{names,Fn.Code{k}} Metadata.Code{cn,mn,Fn.Code{p},mode}:
      match h:
        case Vertex.Box{Vertex.Box{Subset.Member{v,proof}}}: {==}

# [proof->req~formalcd-metamodel-realization~1]
def reserved_identity(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +h: Arrow.Head(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.PredefStrIn{}))) -> Literal(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.PredefStrIn{}),h):
  match image:
    case Image.Code{label,Fn.Code{referent},representative}: {==}
