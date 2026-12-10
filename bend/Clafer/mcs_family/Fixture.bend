import Base
import ./SourceFixture.bend as Source
import ./PositiveFixture.bend as Positive
import ./RoleFixture.bend as Role
import ./Family.bend as Family
import ./Reference.bend as Reference
import ./Roles.bend as Roles
import ./Canonical.bend as Canonical
import ./Cojoining.bend as Cojoining
import ./Occurrence.bend as Occurrence
import ./Shared.bend as Shared
import ../shape/Slots.bend as Slots
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/semantic/Fixture.bend as Logic

# [proof->req~clafer-mcs-disciplines~1]
def cojoining() -> Cojoining.Cojoining<Nat,Nat,Source.family(),Canonical.code(Nat,Source.family())>:
  Canonical.cojoining(Nat,Source.family())

def graph() -> Graph.Shape<Nat,Occurrence.MapId<Nat,Source.family()>>:
  Roles.graph(Nat,Nat,Source.family(),Canonical.code(Nat,Source.family()))

def endpoints() -> Graph.ShapeValid(Nat,Occurrence.MapId<Nat,Source.family()>,graph()):
  Canonical.endpoints(Nat,Source.family(),Source.live(),Source.live(),Source.live(),Source.live())

def source(+edge: Occurrence.MapId<Nat,Source.family()>) -> Nat:
  Role.source_at(graph(),edge,endpoints())

def target(+edge: Occurrence.MapId<Nat,Source.family()>) -> Nat:
  Role.target_at(graph(),edge,endpoints())

def head(+owner: Nat) -> Nat:
  Fn.observe(Nat,Nat,Roles.heads(Nat,Nat,Source.family(),Canonical.code(Nat,Source.family())),owner,c => Canonical.live(Nat,Source.family(),Source.live())(c,Roles.head(Nat,Source.family(),c)))

# [proof->req~clafer-mcs-disciplines~1]
def head_exact(+owner: Nat) -> {head(owner) == owner : Nat}:
  {==}

# [proof->req~clafer-mcs-disciplines~1]
def head_incidence() -> ({source(Role.head_inclusion()) == 2n : Nat} & {target(Role.head_inclusion()) == 1n : Nat}):
  ({==},{==})

# [proof->req~clafer-mcs-disciplines~1]
def source_incidence() -> ({source(Role.source_inclusion()) == 0n : Nat} & {target(Role.source_inclusion()) == 0n : Nat}):
  ({==},{==})

# [proof->req~clafer-mcs-disciplines~1]
def target_incidence() -> ({source(Role.target_inclusion()) == 1n : Nat} & {target(Role.target_inclusion()) == 2n : Nat}):
  ({==},{==})

# Exact selected-super slots make owner1's absent super uninhabited.
# [proof->req~clafer-mcs-disciplines~1]
def no_super(slot: Occurrence.At(Nat,Source.family(),1n)) -> Empty:
  match slot:
    case Occurrence.SelectedBox{absent}: absent

# The root's parentless-basic shape has no ordinary map occurrence.
# [proof->req~clafer-mcs-disciplines~1]
def root_no_maps(slot: Family.Maps(Nat,Source.family(),0n)) -> Empty:
  match slot:
    case Family.MapBox{Slots.HeadMap{absent}}: absent
    case Family.MapBox{Slots.ParentMap{absent}}: absent
    case Family.MapBox{Slots.DereferenceMap{absent}}: absent
    case Family.MapBox{Slots.TargetMap{absent,other}}: absent

def mode_value(mode: Metadata.Mode) -> Nat:
  match mode:
    case Metadata.Ordinary{}: 0n
    case Metadata.Inclusion{}: 1n
    case Metadata.Bag{}: 2n

def observed_mode(+edge: Occurrence.MapId<Nat,Source.family()>) -> Metadata.Mode:
  Fn.observe(Occurrence.MapId<Nat,Source.family()>,Metadata.Mode,Occurrence.modes(Nat,Source.family()),edge,e => (Occurrence.mode_function(Nat,0n,Source.row,e),{==}))

# [proof->req~clafer-mcs-disciplines~1]
def inclusion_mode() -> {observed_mode(Role.head_inclusion()) == Metadata.Inclusion{} : Metadata.Mode}:
  {==}

# [proof->req~clafer-mcs-disciplines~1]
def ordinary_owner() -> {Occurrence.owner(Nat,Source.family(),Role.head_map()) == 1n : Nat}:
  {==}

# [proof->req~clafer-mcs-disciplines~1]
def inclusion_owner() -> {Occurrence.owner(Nat,Source.family(),Role.head_inclusion()) == 2n : Nat}:
  {==}

def parallel_map() -> Occurrence.MapId<Nat,Source.family()>:
  Occurrence.Ordinary{2n,Family.MapBox{Slots.HeadMap{Unit{}}}}

# [proof->req~clafer-mcs-disciplines~1]
def parallel_endpoints() -> ({source(Role.target_map()) == source(parallel_map()) : Nat} & {target(Role.target_map()) == target(parallel_map()) : Nat}):
  ({==},{==})

def is_one(value: Nat) -> Bool:
  match value:
    case 0n: False{}
    case 1n+n:
      match n:
        case 0n: True{}
        case 1n+k: False{}

# Distinct owners retain different original identities even at equal endpoints.
# [proof->req~clafer-mcs-disciplines~1]
def parallel_distinct(same: {Role.target_map() == parallel_map() : Occurrence.MapId<Nat,Source.family()>}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Nat,Bool,is_one,1n,2n,Occurrence.owner_unique(Nat,Source.family(),Role.target_map(),parallel_map(),same))))
