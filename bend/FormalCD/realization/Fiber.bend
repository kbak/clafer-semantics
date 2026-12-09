import Base
import ../../DPGraph/family/Dependent.bend as Dependent
import ../../DPGraph/family/Family.bend as Family

# Fiber inverses compare original sum indices. Membership proofs do not add
# occurrences, and no equality of such proofs is required.
def cast(-F: Data, -I: @f: F -> Data, -f: F, -g: F, path: {f == g : F}, i: I(f)) -> I(g):
  %path : I(_)
  i

def extract(-F: Data, -I: @f: F -> Data, -f: F, h: Dependent.Head<F,I>, path: {Dependent.source(F,I,h) == f : F}) -> I(f):
  match h:
    case Dependent.Head{g,i}:
      cast(F,I,g,f,path,i)

# [proof->req~span-family-correspondence~1]
def head_extract(-F: Data, -I: @f: F -> Data, -f: F, +h: Dependent.Head<F,I>, +path: {Dependent.source(F,I,h) == f : F}) ->
    {Dependent.Head{f,extract(F,I,f,h,path)} == h : Dependent.Head<F,I>}:
  match h:
    case Dependent.Head{g,i}:
      %p@path : {Dependent.Head{_,cast(F,I,g,_,p,i)} == Dependent.Head{g,i} : Dependent.Head<F,I>}
      {==}

# [proof->req~span-family-correspondence~1]
def extract_head(-F: Data, -I: @f: F -> Data, +f: F, +i: I(f)) ->
    {extract(F,I,f,Dependent.Head{f,i},{==}) == i : I(f)}:
  {==}

# [impl->req~span-family-correspondence~1]
def to_index(-F: Data, -E: Data, -I: @f: F -> Data, +code: Dependent.Code<F,E,I>, -f: F,
             x: Family.Fiber<F,E,Dependent.Head<F,I>,Dependent.sum(F,E,I,code),f>) -> I(f):
  match code:
    case Dependent.Code{eval}:
      match x:
        case Family.Fiber{h,path}:
          extract(F,I,f,h,path)

# [proof->req~span-family-correspondence~1]
def index_roundtrip(-F: Data, -E: Data, -I: @f: F -> Data, +code: Dependent.Code<F,E,I>, +f: F, +i: I(f)) ->
    {to_index(F,E,I,code,f,Dependent.member(F,E,I,code,f,i)) == i : I(f)}:
  match code:
    case Dependent.Code{eval}:
      {==}

# [proof->req~span-family-correspondence~1]
def fiber_roundtrip(-F: Data, -E: Data, -I: @f: F -> Data, +code: Dependent.Code<F,E,I>, +f: F,
                    +x: Family.Fiber<F,E,Dependent.Head<F,I>,Dependent.sum(F,E,I,code),f>) ->
    Family.SameIndex(F,E,Dependent.Head<F,I>,Dependent.sum(F,E,I,code),f,
      Dependent.member(F,E,I,code,f,to_index(F,E,I,code,f,x)),x):
  match code:
    case Dependent.Code{eval}:
      match x:
        case Family.Fiber{h,path}:
          head_extract(F,I,f,h,path)
