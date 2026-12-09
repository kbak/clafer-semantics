import Base
import ./NameContext.bend as Names
import ./ArityContext.bend as Arity
import ./ArityPacket.bend as Packet
import ./FiberDescriptor.bend as Descriptor

# A context fixes its descriptor choice for every complete arity packet.
# It does not supply candidate admission, indexing or discipline validity.
# [impl->req~formalcd-metamodel-disciplines~1]
type Code<-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data> is Data:
  Code{+names: Names.Code<U,Id>, +arities: Arity.Code<U,S,V,E>,
       -describe: @p: Packet.Code<U> -> Descriptor.Code<U,S,A,R,V,E,p>}

def names(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
          c: Code<U,Id,S,A,R,V,E>) -> Names.Code<U,Id>:
  match c:
    case Code{n,a,describe}: n

def arities(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
            c: Code<U,Id,S,A,R,V,E>) -> Arity.Code<U,S,V,E>:
  match c:
    case Code{n,a,describe}: a

# The output is selected by the fixed function, never existentially substituted.
def Selected(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
             c: Code<U,Id,S,A,R,V,E>, -p: Packet.Code<U>, -d: Descriptor.Code<U,S,A,R,V,E,p>) -> Data:
  match c:
    case Code{n,a,describe}: {d == describe(p) : Descriptor.Code<U,S,A,R,V,E,p>}

def At(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
       +c: Code<U,Id,S,A,R,V,E>, -p: Packet.Code<U>) -> Type:
  &d: Descriptor.Code<U,S,A,R,V,E,p> -> Selected(U,Id,S,A,R,V,E,c,p,d)

# Live evidence is about these fixed functions only; descriptor validity is absent.
def Valid(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
          +c: Code<U,Id,S,A,R,V,E>) -> Type:
  Names.Valid<U,Id,names(U,Id,S,A,R,V,E,c)> &
    (Arity.Valid(U,S,V,E,arities(U,Id,S,A,R,V,E,c)) & (@+p: Packet.Code<U> -> At(U,Id,S,A,R,V,E,c,p)))

# [proof->req~formalcd-metamodel-disciplines~1]
def describe(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
             +c: Code<U,Id,S,A,R,V,E>, +p: Packet.Code<U>, valid: Valid(U,Id,S,A,R,V,E,c)) -> At(U,Id,S,A,R,V,E,c,p):
  match valid:
    case (names,(arities,choose)): choose(p)

# Different live evaluations of the same choice cannot select different data.
# [proof->req~formalcd-metamodel-disciplines~1]
def unique(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
           +c: Code<U,Id,S,A,R,V,E>, -p: Packet.Code<U>, -d: Descriptor.Code<U,S,A,R,V,E,p>, -e: Descriptor.Code<U,S,A,R,V,E,p>,
           first: Selected(U,Id,S,A,R,V,E,c,p,d), second: Selected(U,Id,S,A,R,V,E,c,p,e)) ->
    {d == e : Descriptor.Code<U,S,A,R,V,E,p>}:
  match c:
    case Code{n,a,choose}: Equal.trans(Descriptor.Code<U,S,A,R,V,E,p>,d,choose(p),e,first,Equal.sym(Descriptor.Code<U,S,A,R,V,E,p>,e,choose(p),second))

def cast(-U: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
         -p: Packet.Code<U>, -q: Packet.Code<U>, path: {p == q : Packet.Code<U>}, d: Descriptor.Code<U,S,A,R,V,E,p>) -> Descriptor.Code<U,S,A,R,V,E,q>:
  %path : Descriptor.Code<U,S,A,R,V,E,_>
  d

# Native equality induction preserves the chosen descriptor. Full-map transport
# retains its original packet in the meaning witness; it does not reselect.
# [proof->req~formalcd-metamodel-disciplines~1]
def transport(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
              +c: Code<U,Id,S,A,R,V,E>, -p: Packet.Code<U>, -q: Packet.Code<U>, +path: {p == q : Packet.Code<U>},
              +d: Descriptor.Code<U,S,A,R,V,E,p>, selected: Selected(U,Id,S,A,R,V,E,c,p,d)) ->
    Selected(U,Id,S,A,R,V,E,c,q,cast(U,S,A,R,V,E,p,q,path,d)):
  %h@path : Selected(U,Id,S,A,R,V,E,c,_,cast(U,S,A,R,V,E,p,_,h,d))
  selected
