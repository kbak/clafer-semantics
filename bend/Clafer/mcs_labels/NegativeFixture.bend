import Base
import ./SourceFixture.bend as Source
import ./MovedFixture.bend as Moved
import ./Naming.bend as Naming
import ../mcs_family/Family.bend as Family
import ../shape/Slots.bend as Slots
import ../../DPGraph/semantic/Fixture.bend as Logic

# The changed parent name violates the original Table 8 equation; neither
# repeated names nor referent choices can repair this naming obligation.
# [proof->req~clafer-mcs-disciplines~1]
def moved_rejected(proof: Naming.Naming<Source.Owner,Source.Owner,Source.ClassRef,Source.MapRef,Source.family(),Source.roles(),Moved.code()>) -> Empty:
  Logic.false_true(Equal.cong(String,Bool,s => String.eq(s,"parent"),"dref","parent",Naming.ordinary_name(Source.Owner,Source.Owner,Source.ClassRef,Source.MapRef,Source.family(),Source.roles(),Moved.code(),proof,Source.BasicOwner{},Family.MapBox{Slots.ParentMap{Unit{}}})))
