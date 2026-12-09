import Base
import ../structure/Name.bend as Name
import ./Fixture.bend as Fixture
import ../structure/Metadata.bend as Metadata
import ../structure/Supported.bend as Supported
import ../structure/Fixture.bend as Old
import ../vocabulary/Builtins.bend as Builtins
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../DPGraph/signature/Arity.bend as Arity

# Selecting another valid source name changes actual returned metadata while
# preserving syntactic target validity. The original-label law must detect it.
def flavor() -> Bool:
  False{}

def diagram() -> Supported.CD<Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Nat,Old.Edge,Unit,Old.registry(),Builtins.code()>:
  Fixture.target_diagram(flavor())

def metadata() -> Metadata.Code<Nat,Old.Edge,Unit>:
  Fixture.returned_metadata(diagram())

def live() -> Metadata.Live(Nat,Old.Edge,Unit,metadata()):
  Fixture.actual_live(flavor())

# The first name is observed from the actual returned supported diagram.
def main() -> List<&2,Nat>:
  [String.length(Name.text(Metadata.observe_class(Nat,Old.Edge,Unit,metadata(),live(),1n))),
   String.length(Name.text(Metadata.observe_class(Nat,Old.Edge,Unit,metadata(),live(),0n))),
   Fixture.labeled_vertex(Fixture.Vertex{True{},0n},Fixture.label_valid()),
   Fixture.labeled_vertex(Fixture.Vertex{True{},9n},Fixture.label_valid()),
   Fixture.labeled_ordinary(Fixture.label_valid())]
