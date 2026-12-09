import Base
import ./Candidate.bend as Candidate
import ./Repeated.bend as Repeated
import ./Fiber.bend as Fiber

def tag(x: Bool) -> Nat:
  match x:
    case False{}: 0n
    case True{}: 1n

def main() -> List<&2,Nat>:
  [Candidate.observe(0n),Candidate.observe(1n),Candidate.observe(7n),Repeated.count(Repeated.links()),
   tag(Fiber.to_index(Unit,Unit,Repeated.indices,Repeated.code(),Unit{},Repeated.link(False{}))),
   tag(Fiber.to_index(Unit,Unit,Repeated.indices,Repeated.code(),Unit{},Repeated.link(True{})))]
