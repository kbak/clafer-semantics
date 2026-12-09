import Base
import ./Representation.bend as Local
import ./Decode.bend as Decode
import ../reconstruction/Representation.bend as Original
import ../reconstruction/Decode.bend as OriginalDecode
import ../reconstruction/Fields.bend as Fields
import ../reconstruction/Membership.bend as Membership
import ../reconstruction/Same.bend as Same
import ../disciplines/FiberContext.bend as Context
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph

# Forget only the global selector. All local fields are retained unchanged.
# [impl->req~formalcd-realization-boundaries~1]
def code(-U:Data,-Id:Data,-S:Data,-A:@p:S -> Data,-R:@p:S -> Data,-V:Data,-E:Data,
    original:Original.Code<U,Id,S,A,R,V,E>) -> Local.Code<U,Id,S,A,R,V,E>:
  match original:
    case Original.Code{g,m,c,p,d,mode}:
      Local.Code{g,m,Context.names(U,Id,S,A,R,V,E,c),Context.arities(U,Id,S,A,R,V,E,c),p,d,mode}

# [proof->req~formalcd-realization-boundaries~1]
def valid(-U:Data,-Id:Data,-S:Data,-A:@p:S -> Data,-R:@p:S -> Data,-V:Data,-E:Data,
    +original:Original.Code<U,Id,S,A,R,V,E>,proof:Original.Valid(U,Id,S,A,R,V,E,original)) -> Local.Valid(U,Id,S,A,R,V,E,code(U,Id,S,A,R,V,E,original)):
  match original:
    case Original.Code{g,m,c,p,d,mode}:
      match proof:
        case (endpoints,(selected,same)): (endpoints,same)

# Old and local public decoders return the same typed declarations and metadata.
# No equality of opaque proof certificates or global function extensionality is
# needed: the existing Raw Same contract observes their full contents.
# [proof->req~formalcd-metamodel-realization~1]
def raw(-U:Data,-Id:Data,-S:Data,-A:@p:S -> Data,-R:@p:S -> Data,-V:Data,-E:Data,
    -arity:@p:S -> Graph.Shape<A(p),R(p)>,+original:Original.Code<U,Id,S,A,R,V,E>,proof:Original.Valid(U,Id,S,A,R,V,E,original)) ->
    Same.Same(S,A,R,arity,V,E,Id,OriginalDecode.raw(U,Id,S,A,R,V,E,original,proof),Decode.raw(U,Id,S,A,R,V,E,code(U,Id,S,A,R,V,E,original),valid(U,Id,S,A,R,V,E,original,proof))):
  match original:
    case Original.Code{Graph.Shape{source,target},m,c,p,d,mode}:
      match proof:
        case (endpoints,(selected,same)):
          ((Fn.refl(E,V,source),Fn.refl(E,V,target)),
           ((Fn.refl(V,Name.Name,Metadata.class_names(V,E,Id,OriginalDecode.metadata(U,Id,S,A,R,V,E,c,mode))),Fn.refl(E,Name.Name,Metadata.map_names(V,E,Id,OriginalDecode.metadata(U,Id,S,A,R,V,E,c,mode)))),
            (Fn.refl(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,OriginalDecode.metadata(U,Id,S,A,R,V,E,c,mode))),Fn.refl(E,Metadata.Mode,Original.modes(E,mode)))),
           (symbol => binding => declared => Fields.member(S,A,R,arity,V,E,Graph.Shape{source,target},Membership.declarations(U,S,A,R,V,E,p,d),symbol,binding,declared),
            symbol => binding => declared => Fields.member(S,A,R,arity,V,E,Graph.Shape{source,target},Membership.declarations(U,S,A,R,V,E,p,d),symbol,binding,declared)))
