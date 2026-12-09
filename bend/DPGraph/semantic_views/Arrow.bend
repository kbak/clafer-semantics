import Base
import ./Span.bend as Span
import ./Realization.bend as Realization
import ../ambient/Arrow.bend as Raw
import ../ambient/Vertex.bend as Vertex
import ../semantic/Function.bend as Fn

# SoSyM B.1/B.4: designated semantic links and their realization are data.
# No interpretation witness selects or renames the designated carrier.
# [impl->req~setmap-semantic-graph~1]
type Code<-U: Data> is Data:
  Code{+raw: Raw.Code<U>,+span: Span.Code<U>,+realize: Fn.Code<Raw.Head(U,raw),Span.Head(U,span)>}

def raw(-U: Data,code: Code<U>) -> Raw.Code<U>:
  match code:
    case Code{r,s,f}: r

def span(-U: Data,code: Code<U>) -> Span.Code<U>:
  match code:
    case Code{r,s,f}: s

def realize(-U: Data,+code: Code<U>) -> Fn.Code<Raw.Head(U,raw(U,code)),Span.Head(U,span(U,code))>:
  match code:
    case Code{r,s,f}: f

def source(-U: Data,code: Code<U>) -> Vertex.Code<U>:
  Raw.source(U,raw(U,code))

def target(-U: Data,code: Code<U>) -> Vertex.Code<U>:
  Raw.target(U,raw(U,code))

# [impl->req~setmap-semantic-graph~1]
def Valid(-U: Data,+code: Code<U>) -> Type:
  Raw.Valid(U,raw(U,code)) & Realization.Valid<U,raw(U,code),span(U,code),realize(U,code)>

# Standalone arrow equality retains both literal endpoint extents as well as
# its exact semantic span. Supports and realization witnesses are not links.
# [impl->req~span-representation~1]
def Same(-U: Data,+first: Code<U>,+second: Code<U>) -> Type:
  (Vertex.SameExtent(U,source(U,first),source(U,second)) & Vertex.SameExtent(U,target(U,first),target(U,second))) & Span.Same(U,span(U,first),span(U,second))

# [proof->req~span-representation~1]
def refl(-U: Data,+code: Code<U>) -> Same(U,code,code):
  ((Vertex.refl(U,source(U,code)),Vertex.refl(U,target(U,code))),Span.refl(U,span(U,code)))

# [proof->req~span-representation~1]
def sym(-U: Data,+first: Code<U>,+second: Code<U>,same: Same(U,first,second)) -> Same(U,second,first):
  match same:
    case ((sources,targets),spans):
      ((Vertex.symm(U,source(U,first),source(U,second),sources),Vertex.symm(U,target(U,first),target(U,second),targets)),Span.sym(U,span(U,first),span(U,second),spans))

# [proof->req~span-representation~1]
def trans(-U: Data,+first: Code<U>,+second: Code<U>,+third: Code<U>,ab: Same(U,first,second),bc: Same(U,second,third)) -> Same(U,first,third):
  match ab:
    case ((sources,targets),spans):
      match bc:
        case ((sources2,targets2),spans2):
          ((Vertex.trans(U,source(U,first),source(U,second),source(U,third),sources,sources2),Vertex.trans(U,target(U,first),target(U,second),target(U,third),targets,targets2)),Span.trans(U,span(U,first),span(U,second),span(U,third),spans,spans2))

# [proof->req~span-representation~1]
def of_equal(-U: Data,+first: Code<U>,-second: Code<U>,same: {first == second : Code<U>}) -> Same(U,first,second):
  %same : Same(U,first,_)
  refl(U,first)
