import Base
import ./Hom.bend as Hom
import ./Metadata.bend as Preservation
import ./FixtureCommon.bend as Common
import ../structure/Name.bend as Name
import ../structure/Metadata.bend as Metadata
import ../structure/Raw.bend as Raw
import ../structure/Supported.bend as Supported
import ../structure/Arrow.bend as Arrow
import ../vocabulary/Builtins.bend as Builtins
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic

def a() -> Name.Name: Name.Name{"A",{==}}

def b() -> Name.Name: Name.Name{"B",{==}}

def point() -> Graph.Shape<Unit,Unit>:
  Graph.Shape{Fn.Code{x => Unit{}},Fn.Code{x => Unit{}}}

def point_live() -> Graph.ShapeValid(Unit,Unit,point()):
  (e => (Unit{},{==}),e => (Unit{},{==}))

def All(p: Builtin.Symbol, code: Graph.Code<Arity.vertices(p),Arity.edges(p),Unit,Unit>) -> Type: Unit

def all_respects(+p: Builtin.Symbol, +f: Graph.Code<Arity.vertices(p),Arity.edges(p),Unit,Unit>, +g: Graph.Code<Arity.vertices(p),Arity.edges(p),Unit,Unit>,
                 same: Graph.Same(Arity.vertices(p),Arity.edges(p),Unit,Unit,f,g), member: All(p,f)) -> All(p,g): Unit{}

def object() -> Diagram.Object<Builtin.Symbol,Arity.vertices,Arity.edges,Unit,Unit>:
  Diagram.Object{point(),point_live(),All,all_respects}

# All diagrams below are independently well formed; ordinary maps remain valid.
# [proof->req~formalcd-examples~1]
def diagram(+cn: Name.Name, +mn: Name.Name) -> Supported.CD<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Unit,Unit,Empty,Common.registry(),Builtins.code()>:
  Supported.Supported{Builtins.valid(),Common.diagram(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Unit,Unit,Builtins.code(),object(),cn,mn)}

# [proof->req~formalcd-examples~1]
def dp() -> Diagram.Hom<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Unit,Unit,Unit,Unit,point(),point(),All,All>:
  Diagram.identity(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Unit,Unit,point(),All)

def starts_a(text: String) -> Bool:
  match text:
    case SNil{}: False{}
    case SCon{Chr{code},tail}: U32.is_eq(code,65)

def name_clash(eq: Name.Same(b(),a())) -> Empty:
  Logic.false_true(Equal.cong(String,Bool,starts_a,"B","A",eq))

def class_result(+sm: Metadata.Code<Unit,Unit,Empty>, +tm: Metadata.Code<Unit,Unit,Empty>, -map: Graph.Code<Unit,Unit,Unit,Unit>,
                 reject: @+w: Unit -> Preservation.ClassNames(Unit,Unit,Unit,Unit,Empty,sm,tm,Unit{},w) -> Empty,
                 result: Preservation.VertexAt<Unit,Unit,Unit,Unit,Empty,sm,tm,map,Unit{}>) -> Empty:
  match result:
    case Preservation.Vertex{value,mapped,names,annotations}: reject(value,names)

# [proof->req~formalcd-examples~1]
def changed_class(f: Hom.Between(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Unit,Unit,Unit,Unit,Empty,Common.registry(),Builtins.code(),diagram(a(),a()),diagram(b(),a()))) -> Empty:
  match f:
    case Hom.Hom{Diagram.Hom{map,valid,preserves},Preservation.Preserves{vertices,edges}}: class_result(Common.metadata(Unit,Unit,a(),a()),Common.metadata(Unit,Unit,b(),a()),map,w => eq => name_clash(eq),vertices(Unit{}))

def map_result(+sm: Metadata.Code<Unit,Unit,Empty>, +tm: Metadata.Code<Unit,Unit,Empty>, -map: Graph.Code<Unit,Unit,Unit,Unit>,
               reject: @+w: Unit -> Preservation.MapNames(Unit,Unit,Unit,Unit,Empty,sm,tm,Unit{},w) -> Empty,
               result: Preservation.EdgeAt<Unit,Unit,Unit,Unit,Empty,sm,tm,map,Unit{}>) -> Empty:
  match result:
    case Preservation.Edge{value,mapped,names,modes}: reject(value,names)

# [proof->req~formalcd-examples~1]
def changed_map(f: Hom.Between(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Unit,Unit,Unit,Unit,Empty,Common.registry(),Builtins.code(),diagram(a(),a()),diagram(a(),b()))) -> Empty:
  match f:
    case Hom.Hom{Diagram.Hom{map,valid,preserves},Preservation.Preserves{vertices,edges}}: map_result(Common.metadata(Unit,Unit,a(),a()),Common.metadata(Unit,Unit,a(),b()),map,w => eq => name_clash(eq),edges(Unit{}))

def mode_metadata(+mode: Metadata.Mode) -> Metadata.Code<Unit,Unit,Empty>:
  Metadata.Code{Fn.Code{x => a()},Fn.Code{x => Name.inclusion()},Fn.Code{x => Metadata.NoPredefined{}},Fn.Code{x => mode}}

def mode_naming(+mode: Metadata.Mode) -> Metadata.Naming<Unit,Unit,Empty,Common.registry(),mode_metadata(mode)>:
  Metadata.Naming{v => i => h => Logic.absurd(Metadata.CanonicalAt(Unit,Unit,Empty,Common.registry(),mode_metadata(mode),v,i),i),
    v => h => i => eq => i,v => w => i => hv => hw => Logic.absurd({v == w : Unit},i),e => eq => {==}}

def mode_defaults(+mode: Metadata.Mode) -> Raw.Defaults<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Unit,Unit,Empty,Builtins.code(),point(),All,mode_metadata(mode)>:
  Raw.Defaults{e => eq => (Arrow.inclusion_valid(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Unit,Unit,Builtins.code(),point(),e,Builtins.at(Builtin.Inclusion{}),point_live()),Unit{}),
    e => eq => (Arrow.set_valued_valid(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Unit,Unit,Builtins.code(),point(),e,Builtins.at(Builtin.SetValued{}),point_live()),Unit{})}

# Authored defaults make each of the three modes independently valid.
# [proof->req~formalcd-examples~1]
def mode_diagram(+mode: Metadata.Mode) -> Supported.CD<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Unit,Unit,Empty,Common.registry(),Builtins.code()>:
  Supported.Supported{Builtins.valid(),Raw.CD{Raw.Raw{object(),mode_metadata(mode)},(mode_naming(mode),mode_defaults(mode))}}

def mode_result(-Answer: Type, +sm: Metadata.Code<Unit,Unit,Empty>, +tm: Metadata.Code<Unit,Unit,Empty>, -map: Graph.Code<Unit,Unit,Unit,Unit>,
                finish: @+w: Unit -> Preservation.Modes(Unit,Unit,Unit,Unit,Empty,sm,tm,Unit{},w) -> Answer,
                result: Preservation.EdgeAt<Unit,Unit,Unit,Unit,Empty,sm,tm,map,Unit{}>) -> Answer:
  match result:
    case Preservation.Edge{value,mapped,names,modes}: finish(value,modes)

# [proof->req~formalcd-examples~1]
def mode_preserved(+source: Metadata.Mode, +target: Metadata.Mode,
    f: Hom.Between(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Unit,Unit,Unit,Unit,Empty,Common.registry(),Builtins.code(),mode_diagram(source),mode_diagram(target))) -> {target == source : Metadata.Mode}:
  match f:
    case Hom.Hom{Diagram.Hom{map,valid,preserves},Preservation.Preserves{vertices,edges}}: mode_result({target == source : Metadata.Mode},mode_metadata(source),mode_metadata(target),map,w => eq => eq,edges(Unit{}))

# [proof->req~formalcd-examples~1]
def bag_to_ordinary(f: Hom.Between(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Unit,Unit,Unit,Unit,Empty,Common.registry(),Builtins.code(),mode_diagram(Metadata.Bag{}),mode_diagram(Metadata.Ordinary{}))) -> Empty:
  Common.bag_ordinary(Equal.sym(Metadata.Mode,Metadata.Ordinary{},Metadata.Bag{},mode_preserved(Metadata.Bag{},Metadata.Ordinary{},f)))

# [proof->req~formalcd-examples~1]
def ordinary_to_inclusion(f: Hom.Between(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Unit,Unit,Unit,Unit,Empty,Common.registry(),Builtins.code(),mode_diagram(Metadata.Ordinary{}),mode_diagram(Metadata.Inclusion{}))) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Metadata.Mode,Bool,Common.is_inclusion,Metadata.Inclusion{},Metadata.Ordinary{},mode_preserved(Metadata.Ordinary{},Metadata.Inclusion{},f))))

def reserved() -> Name.Name: Name.Name{"P",{==}}

def registry() -> Metadata.Registry<Bool>:
  Metadata.Registry{Fn.Code{i => reserved()},Fn.Code{i => Metadata.Singleton{}}}

def no_edge(e: Empty) -> Unit:
  match e:

def empty_shape() -> Graph.Shape<Unit,Empty>:
  Graph.Shape{Fn.Code{no_edge},Fn.Code{no_edge}}

def empty_live() -> Graph.ShapeValid(Unit,Empty,empty_shape()):
  (e => (no_edge(e),{==}),e => (no_edge(e),{==}))

def EmptyAll(p: Builtin.Symbol, b: Graph.Code<Arity.vertices(p),Arity.edges(p),Unit,Empty>) -> Type: Unit

def empty_object() -> Diagram.Object<Builtin.Symbol,Arity.vertices,Arity.edges,Unit,Empty>:
  Diagram.Object{empty_shape(),empty_live(),EmptyAll,p => b => c => eq => member => Unit{}}

def annotation_name(annotation: Metadata.Annotation<Bool>) -> Name.Name:
  match annotation:
    case Metadata.NoPredefined{}: a()
    case Metadata.Predefined{i}: reserved()

def annotated(+annotation: Metadata.Annotation<Bool>) -> Metadata.Code<Unit,Empty,Bool>:
  Metadata.Code{Fn.Code{x => annotation_name(annotation)},Fn.Code{x => Name.inclusion()},Fn.Code{x => annotation},Fn.Code{x => Metadata.Bag{}}}

def has_predefined(annotation: Metadata.Annotation<Bool>) -> Bool:
  match annotation:
    case Metadata.NoPredefined{}: False{}
    case Metadata.Predefined{i}: True{}

def none_some(+i: Bool, same: {Metadata.NoPredefined{} == Metadata.Predefined{i} : Metadata.Annotation<Bool>}) -> Empty:
  Logic.false_true(Equal.cong(Metadata.Annotation<Bool>,Bool,has_predefined,Metadata.NoPredefined{},Metadata.Predefined{i},same))

def some_none(+i: Bool, same: {Metadata.Predefined{i} == Metadata.NoPredefined{} : Metadata.Annotation<Bool>}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Metadata.Annotation<Bool>,Bool,has_predefined,Metadata.Predefined{i},Metadata.NoPredefined{},same)))

def unit_equal(+x: Unit, +y: Unit) -> {x == y : Unit}:
  match x y:
    case Unit{} Unit{}: {==}

def annotated_naming(+annotation: Metadata.Annotation<Bool>) -> Metadata.Naming<Unit,Empty,Bool,registry(),annotated(annotation)>:
  match annotation:
    case Metadata.NoPredefined{}:
      Metadata.Naming{v => i => h => Logic.absurd(Name.Same(a(),reserved()),none_some(i,h)),
        v => h => i => eq => Logic.false_true(Equal.cong(String,Bool,starts_a,"P","A",eq)),
        v => w => i => hv => hw => unit_equal(v,w),e => h => Logic.absurd(Name.Same(Name.inclusion(),Name.inclusion()),e)}
    case Metadata.Predefined{key}:
      Metadata.Naming{v => i => h => {==},
        v => h => i => eq => some_none(key,h),
        v => w => i => hv => hw => unit_equal(v,w),e => h => Logic.absurd(Name.Same(Name.inclusion(),Name.inclusion()),e)}

def annotated_defaults(+annotation: Metadata.Annotation<Bool>) -> Raw.Defaults<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Unit,Empty,Bool,Builtins.code(),empty_shape(),EmptyAll,annotated(annotation)>:
  Raw.Defaults{e => h => Logic.absurd(Diagram.Declared(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Unit,Empty,empty_shape(),EmptyAll,Builtin.Inclusion{},Arrow.inclusion(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,Unit,Empty,Builtins.code(),empty_shape(),e)),e),
    e => h => Logic.absurd(Diagram.Declared(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Unit,Empty,empty_shape(),EmptyAll,Builtin.SetValued{},Arrow.set_valued(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,Unit,Empty,Builtins.code(),empty_shape(),e)),e)}

# The registry may give different identifiers the same canonical name. They
# remain distinct optional annotations even though class names then agree.
# [proof->req~formalcd-examples~1]
def annotated_diagram(+annotation: Metadata.Annotation<Bool>) -> Supported.CD<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Unit,Empty,Bool,registry(),Builtins.code()>:
  Supported.Supported{Builtins.valid(),Raw.CD{Raw.Raw{empty_object(),annotated(annotation)},(annotated_naming(annotation),annotated_defaults(annotation))}}

# [proof->req~formalcd-examples~1]
def annotated_dp() -> Diagram.Hom<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Unit,Empty,Unit,Empty,empty_shape(),empty_shape(),EmptyAll,EmptyAll>:
  Diagram.identity(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Unit,Empty,empty_shape(),EmptyAll)

def annotation_result(-Answer: Type, +sm: Metadata.Code<Unit,Empty,Bool>, +tm: Metadata.Code<Unit,Empty,Bool>, -map: Graph.Code<Unit,Empty,Unit,Empty>,
                      finish: @+w: Unit -> Preservation.Annotations(Unit,Empty,Unit,Empty,Bool,sm,tm,Unit{},w) -> Answer,
                      result: Preservation.VertexAt<Unit,Empty,Unit,Empty,Bool,sm,tm,map,Unit{}>) -> Answer:
  match result:
    case Preservation.Vertex{value,mapped,names,annotations}: finish(value,annotations)

# [proof->req~formalcd-examples~1]
def annotations_preserved(+source: Metadata.Annotation<Bool>, +target: Metadata.Annotation<Bool>,
    f: Hom.Between(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Unit,Empty,Unit,Empty,Bool,registry(),Builtins.code(),annotated_diagram(source),annotated_diagram(target))) ->
    {target == source : Metadata.Annotation<Bool>}:
  match f:
    case Hom.Hom{Diagram.Hom{map,valid,preserves},Preservation.Preserves{vertices,edges}}:
      annotation_result({target == source : Metadata.Annotation<Bool>},annotated(source),annotated(target),map,w => eq => eq,vertices(Unit{}))

def annotation_value(annotation: Metadata.Annotation<Bool>) -> Bool:
  match annotation:
    case Metadata.NoPredefined{}: False{}
    case Metadata.Predefined{i}: i

# [proof->req~formalcd-examples~1]
def changed_identifier(f: Hom.Between(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Unit,Empty,Unit,Empty,Bool,registry(),Builtins.code(),annotated_diagram(Metadata.Predefined{False{}}),annotated_diagram(Metadata.Predefined{True{}}))) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Metadata.Annotation<Bool>,Bool,annotation_value,Metadata.Predefined{True{}},Metadata.Predefined{False{}},
    annotations_preserved(Metadata.Predefined{False{}},Metadata.Predefined{True{}},f))))

# [proof->req~formalcd-examples~1]
def missing_annotation(f: Hom.Between(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Unit,Empty,Unit,Empty,Bool,registry(),Builtins.code(),annotated_diagram(Metadata.NoPredefined{}),annotated_diagram(Metadata.Predefined{True{}}))) -> Empty:
  some_none(True{},annotations_preserved(Metadata.NoPredefined{},Metadata.Predefined{True{}},f))
