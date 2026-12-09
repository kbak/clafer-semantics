import Base
import ./SourceFixture.bend as Source
import ./Roles.bend as Roles
import ./Canonical.bend as Canonical
import ./MovedFixture.bend as Moved

# This chooses the actual endpoint assignment while retaining every occurrence.
# [impl->req~clafer-mcs-disciplines~1]
def parent_resolved() -> Bool:
  True{}

def code_at(choice: Bool) -> Roles.Code<Nat,Nat,Source.family()>:
  match choice:
    case True{}: Canonical.code(Nat,Source.family())
    case False{}: Moved.code()

def code() -> Roles.Code<Nat,Nat,Source.family()>:
  code_at(parent_resolved())

def live_at(+choice: Bool) -> Roles.Live(Nat,Nat,Source.family(),code_at(choice)):
  match choice:
    case True{}: Canonical.live(Nat,Source.family(),Source.live())
    case False{}: Moved.live()

def live() -> Roles.Live(Nat,Nat,Source.family(),code()):
  live_at(parent_resolved())
