import Base
import ./Hom.bend as Hom
import ./Metadata.bend as Preservation
import ./Reduct.bend as Reduct
import ./FixtureCommon.bend as Common
import ./FixtureLift.bend as Lift
import ./Candidate.bend as Candidate
import ../structure/Name.bend as Name
import ../structure/Metadata.bend as Metadata
import ../structure/Raw.bend as Raw
import ../structure/Supported.bend as Supported
import ../vocabulary/Extension.bend as Extension
import ../../DPGraph/semantic/Finite.bend as Finite
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Semantics.bend as Semantics
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/restriction/Fixture.bend as Models
import ../../DPGraph/restriction/Model.bend as Model

def metadata() -> Metadata.Code<Finite.Vertex,Bool,Empty>:
  Common.metadata(Finite.Vertex,Bool,Common.class_name(),Common.map_name())

def raw_source() -> Raw.CD<Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),Extension.include(Unit),Finite.Vertex,Bool,Empty,Common.registry(),Extension.code(Unit,Finite.Vertices,Finite.Arrows)>:
  Common.diagram(Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),Extension.include(Unit),Finite.Vertex,Bool,
    Extension.code(Unit,Finite.Vertices,Finite.Arrows),Lift.object(Finite.Source,Finite.source_ext),Common.class_name(),Common.map_name())

def raw_target() -> Raw.CD<Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),Extension.include(Unit),Finite.Vertex,Bool,Empty,Common.registry(),Extension.code(Unit,Finite.Vertices,Finite.Arrows)>:
  Common.diagram(Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),Extension.include(Unit),Finite.Vertex,Bool,
    Extension.code(Unit,Finite.Vertices,Finite.Arrows),Lift.object(Finite.Target,Finite.target_ext),Common.class_name(),Common.map_name())

def final_ext(+p: Unit, +b: Graph.Code<Finite.Vertex,Bool,Finite.Vertex,Bool>, +c: Graph.Code<Finite.Vertex,Bool,Finite.Vertex,Bool>,
              same: Graph.Same(Finite.Vertex,Bool,Finite.Vertex,Bool,b,c), member: Finite.Final(p,b)) -> Finite.Final(p,c):
  Graph.trans(Finite.Vertex,Bool,Finite.Vertex,Bool,c,b,Graph.compose(Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.collapse(),Finite.swap()),
    Graph.sym(Finite.Vertex,Bool,Finite.Vertex,Bool,b,c,same),member)

def raw_final() -> Raw.CD<Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),Extension.include(Unit),Finite.Vertex,Bool,Empty,Common.registry(),Extension.code(Unit,Finite.Vertices,Finite.Arrows)>:
  Common.diagram(Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),Extension.include(Unit),Finite.Vertex,Bool,
    Extension.code(Unit,Finite.Vertices,Finite.Arrows),Lift.object(Finite.Final,final_ext),Common.class_name(),Common.map_name())

def source() -> Supported.CD<Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),Extension.include(Unit),Finite.Vertex,Bool,Empty,Common.registry(),Extension.code(Unit,Finite.Vertices,Finite.Arrows)>:
  Supported.Supported{Extension.valid(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),raw_source()}

def target() -> Supported.CD<Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),Extension.include(Unit),Finite.Vertex,Bool,Empty,Common.registry(),Extension.code(Unit,Finite.Vertices,Finite.Arrows)>:
  Supported.Supported{Extension.valid(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),raw_target()}

def final() -> Supported.CD<Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),Extension.include(Unit),Finite.Vertex,Bool,Empty,Common.registry(),Extension.code(Unit,Finite.Vertices,Finite.Arrows)>:
  Supported.Supported{Extension.valid(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),raw_final()}

# The map identifies distinct original edge identities, which is permitted.
# [proof->req~formalcd-examples~1]
def collapse() -> Hom.Between(Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),Extension.include(Unit),Finite.Vertex,Bool,Finite.Vertex,Bool,Empty,
    Common.registry(),Extension.code(Unit,Finite.Vertices,Finite.Arrows),source(),target()):
  Hom.Hom{Lift.hom(Finite.Source,Finite.Target,Finite.collapse_hom()),
    Preservation.Preserves{v => Preservation.Vertex{v,{==},{==},{==}},e => Preservation.Edge{False{},{==},{==},{==}}}}

# [proof->req~formalcd-examples~1]
def swap() -> Hom.Between(Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),Extension.include(Unit),Finite.Vertex,Bool,Finite.Vertex,Bool,Empty,
    Common.registry(),Extension.code(Unit,Finite.Vertices,Finite.Arrows),target(),final()):
  Hom.Hom{Lift.hom(Finite.Target,Finite.Final,Finite.swap_hom()),
    Preservation.Preserves{v => Preservation.Vertex{v,{==},{==},{==}},e => Preservation.Edge{Bool.not(e),{==},{==},{==}}}}

# [proof->req~formalcd-examples~1]
def composite() -> Hom.Between(Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),Extension.include(Unit),Finite.Vertex,Bool,Finite.Vertex,Bool,Empty,
    Common.registry(),Extension.code(Unit,Finite.Vertices,Finite.Arrows),source(),final()):
  Hom.compose_between(Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),Extension.include(Unit),Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.Vertex,Bool,Empty,
    Common.registry(),Extension.code(Unit,Finite.Vertices,Finite.Arrows),source(),target(),final(),collapse(),swap())

def interpretation() -> Semantics.Interpretation<Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Finite.Vertex,Bool>:
  Semantics.Interpretation{Finite.source_shape(),Finite.source_valid(),Lift.Lift(Models.Meaning),
    p => b => c => same => proof => Lift.respects(Models.Meaning,Models.meaning_respects,p,b,c,same,proof)}

def target_model() -> Model.Model<Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),Finite.Vertex,Bool,Finite.Vertex,Bool,
    Finite.source_shape(),Finite.source_shape(),Lift.Lift(Finite.Target),Lift.Lift(Models.Meaning)>:
  Lift.model(Finite.Target,Models.Meaning,Models.target_model())

def final_model() -> Model.Model<Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),Finite.Vertex,Bool,Finite.Vertex,Bool,
    Finite.source_shape(),Finite.source_shape(),Lift.Lift(Finite.Final),Lift.Lift(Models.Meaning)>:
  Lift.model(Finite.Final,Models.Meaning,Models.final_model())

# [proof->req~formalcd-examples~1]
def restricted() -> Model.Model<Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),Finite.Vertex,Bool,Finite.Vertex,Bool,
    Finite.source_shape(),Finite.source_shape(),Lift.Lift(Finite.Source),Lift.Lift(Models.Meaning)>:
  Reduct.interpreted(Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.Vertex,Bool,Empty,
    Finite.source_shape(),Finite.source_shape(),Lift.Lift(Finite.Source),Lift.Lift(Finite.Target),metadata(),metadata(),collapse(),interpretation(),target_model())

def move_isolated(x: Finite.Vertex) -> Finite.Vertex:
  match x:
    case Finite.Start{}: Finite.Start{}
    case Finite.Finish{}: Finite.Finish{}
    case Finite.Isolated{}: Finite.Start{}

def alternative_code() -> Graph.Code<Finite.Vertex,Bool,Finite.Vertex,Bool>:
  Graph.Code{Fn.Code{move_isolated},Fn.Code{x => True{}}}

def alternative_valid() -> Graph.Valid(Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Finite.source_shape(),alternative_code()):
  (v => (move_isolated(v),{==}),e => (True{},({==},({==},{==}))))

def alternative_holds(+p: Unit, +b: Graph.Code<Finite.Vertex,Bool,Finite.Vertex,Bool>,
                       declared: Diagram.Declared(Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.source_shape(),Finite.Source,p,b)) ->
    Models.Meaning(p,Graph.compose(Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.Vertex,Bool,b,alternative_code())):
  match b:
    case Graph.Code{Fn.Code{v},Fn.Code{e}}: x => {==}

def alternative() -> Model.Model<Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),Finite.Vertex,Bool,Finite.Vertex,Bool,
    Finite.source_shape(),Finite.source_shape(),Lift.Lift(Finite.Source),Lift.Lift(Models.Meaning)>:
  Lift.model(Finite.Source,Models.Meaning,Model.Model{alternative_code(),alternative_valid(),alternative_holds})

def choose_restriction(choice: Bool) -> Model.Model<Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),Finite.Vertex,Bool,Finite.Vertex,Bool,
    Finite.source_shape(),Finite.source_shape(),Lift.Lift(Finite.Source),Lift.Lift(Models.Meaning)>:
  match choice:
    case True{}: restricted()
    case False{}: alternative()

def candidate() -> Model.Model<Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),Finite.Vertex,Bool,Finite.Vertex,Bool,
    Finite.source_shape(),Finite.source_shape(),Lift.Lift(Finite.Source),Lift.Lift(Models.Meaning)>:
  choose_restriction(Candidate.restriction())

def hom_edge(-P: @p: Unit -> @b: Graph.Code<Finite.Vertex,Bool,Finite.Vertex,Bool> -> Type,
             -Q: @p: Unit -> @b: Graph.Code<Finite.Vertex,Bool,Finite.Vertex,Bool> -> Type, +x: Bool,
             f: Hom.Hom<Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),
               Finite.Vertex,Bool,Finite.Vertex,Bool,Empty,Finite.source_shape(),Finite.source_shape(),Lift.Lift(P),Lift.Lift(Q),metadata(),metadata()>) -> Bool:
  match f:
    case Hom.Hom{Diagram.Hom{code,valid,preserves},metadata}:
      Finite.edge_read(code,x,Graph.realizes(Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Finite.source_shape(),code,valid))

def model_vertex(+x: Finite.Vertex,
                 m: Model.Model<Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),Finite.Vertex,Bool,Finite.Vertex,Bool,
                   Finite.source_shape(),Finite.source_shape(),Lift.Lift(Finite.Source),Lift.Lift(Models.Meaning)>) -> Finite.Vertex:
  match m:
    case Model.Model{Graph.Code{v,e},(vl,el),holds}:
      Fn.observe(Finite.Vertex,Finite.Vertex,v,x,vl)

def model_edge(+x: Bool,
               m: Model.Model<Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),Finite.Vertex,Bool,Finite.Vertex,Bool,
                 Finite.source_shape(),Finite.source_shape(),Lift.Lift(Finite.Source),Lift.Lift(Models.Meaning)>) -> Bool:
  match m:
    case Model.Model{Graph.Code{v,e},(vl,el),holds}:
      Fn.observe(Bool,Bool,e,x,y => Graph.edge_value(Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Finite.source_shape(),Graph.Code{v,e},y,el(y)))

# A valid CD and a valid candidate graph map need not satisfy its declarations.
# [proof->req~formalcd-examples~1]
def identity_not_model(h: Model.IsModel(Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),
    Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Lift.Lift(Finite.Source),Lift.Lift(Models.Meaning),Graph.identity(Finite.Vertex,Bool))) -> Empty:
  Logic.false_true(h(Inr{Unit{}},Graph.identity(Finite.Vertex,Bool),
    (Graph.valid_identity(Finite.Vertex,Bool,Finite.source_shape()),Graph.refl(Finite.Vertex,Bool,Finite.Vertex,Bool,Graph.identity(Finite.Vertex,Bool))))(False{}))

def main() -> List<&2,Nat>:
  [Finite.bool_tag(hom_edge(Finite.Source,Finite.Target,False{},collapse())),
   Finite.bool_tag(hom_edge(Finite.Source,Finite.Target,True{},collapse())),
   Finite.bool_tag(hom_edge(Finite.Source,Finite.Final,True{},composite())),
   Finite.vertex_tag(model_vertex(Finite.Isolated{},candidate())),
   Finite.bool_tag(model_edge(True{},restricted()))]
