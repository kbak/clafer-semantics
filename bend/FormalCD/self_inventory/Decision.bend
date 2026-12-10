import Base

# Constructive equality for the concrete inventory's natural-number labels.
# No equality decision is assumed for arbitrary semantic domains.
type Decision<-a: Nat, -b: Nat> is Type:
  Same{+path: {a == b : Nat}}
  Different{refute: {a == b : Nat} -> Empty}

def zero_case(n: Nat) -> Type:
  match n:
    case 0n: Unit
    case 1n+p: Empty

def zero_next(-n: Nat, path: {0n == 1n+n : Nat}) -> Empty:
  %path : zero_case(_)
  Unit{}

def previous(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+p: p

def lift(-a: Nat, -b: Nat, d: Decision<a,b>) -> Decision<1n+a,1n+b>:
  match d:
    case Same{path}: Same{Equal.cong(Nat,Nat,x => 1n+x,a,b,path)}
    case Different{refute}: Different{path => refute(Equal.cong(Nat,Nat,previous,1n+a,1n+b,path))}

def decide(+a: Nat, +b: Nat) -> Decision<a,b>:
  match a b:
    case 0n 0n: Same{{==}}
    case 0n 1n+q: Different{zero_next(q)}
    case 1n+p 0n: Different{path => zero_next(p,Equal.sym(Nat,1n+p,0n,path))}
    case 1n+p 1n+q: lift(p,q,decide(p,q))
