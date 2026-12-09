import Base
import ./Shape.bend as Shape
import ./Vocabulary.bend as Meta
import ./Bindings.bend as Bindings
import ./Metadata.bend as MetaData
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../FormalCD/vocabulary/Extension.bend as Extension
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index

# Immutable full binding actions: no symbol-only or edge-count equivalence.

# [proof->req~clafer-mcs-metamodel~1]
def partition_vertex_center() -> Fn.At(Arity.Fan<Index.At(2n)>,Shape.Node,Graph.vertex_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Bindings.partition()),Arity.Center{},Shape.Role{}):
  {==}

# [proof->req~clafer-mcs-metamodel~1]
def partition_vertex_class() -> Fn.At(Arity.Fan<Index.At(2n)>,Shape.Node,Graph.vertex_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Bindings.partition()),Arity.Member{Index.ZeroIndex{}},Shape.ClassRole{}):
  {==}

# [proof->req~clafer-mcs-metamodel~1]
def partition_vertex_map() -> Fn.At(Arity.Fan<Index.At(2n)>,Shape.Node,Graph.vertex_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Bindings.partition()),Arity.Member{Index.NextIndex{Index.ZeroIndex{}}},Shape.MapRole{}):
  {==}

# [proof->req~clafer-mcs-metamodel~1]
def partition_edge_class() -> Fn.At(Index.At(2n),Shape.Edge,Graph.edge_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Bindings.partition()),Index.ZeroIndex{},Shape.ClassIn{}):
  {==}

# [proof->req~clafer-mcs-metamodel~1]
def partition_edge_map() -> Fn.At(Index.At(2n),Shape.Edge,Graph.edge_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Bindings.partition()),Index.NextIndex{Index.ZeroIndex{}},Shape.MapIn{}):
  {==}

# [proof->req~clafer-mcs-metamodel~1]
def key_vertex_center() -> Fn.At(Arity.Fan<Index.At(2n)>,Shape.Node,Graph.vertex_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Bindings.key()),Arity.Center{},Shape.Formula{}):
  {==}

# [proof->req~clafer-mcs-metamodel~1]
def key_vertex_map() -> Fn.At(Arity.Fan<Index.At(2n)>,Shape.Node,Graph.vertex_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Bindings.key()),Arity.Member{Index.ZeroIndex{}},Shape.MapRole{}):
  {==}

# [proof->req~clafer-mcs-metamodel~1]
def key_vertex_signature() -> Fn.At(Arity.Fan<Index.At(2n)>,Shape.Node,Graph.vertex_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Bindings.key()),Arity.Member{Index.NextIndex{Index.ZeroIndex{}}},Shape.Signature{}):
  {==}

# [proof->req~clafer-mcs-metamodel~1]
def key_edge_args() -> Fn.At(Index.At(2n),Shape.Edge,Graph.edge_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Bindings.key()),Index.ZeroIndex{},Shape.Args{}):
  {==}

# [proof->req~clafer-mcs-metamodel~1]
def key_edge_pred() -> Fn.At(Index.At(2n),Shape.Edge,Graph.edge_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Bindings.key()),Index.NextIndex{Index.ZeroIndex{}},Shape.Pred{}):
  {==}

# nd/ad both retain the complete graph, including every vertex.
# [proof->req~clafer-mcs-metamodel~1]
def discipline_vertex(+p: Meta.Discipline,+x: Shape.Node) ->
    Fn.At(Shape.Node,Shape.Node,Graph.vertex_code(Shape.Node,Shape.Edge,Shape.Node,Shape.Edge,Formula.binding(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Meta.discipline(p))),x,x):
  {==}

# nd/ad both retain the complete graph, including every vertex.
# [proof->req~clafer-mcs-metamodel~1]
def discipline_edge(+p: Meta.Discipline,+x: Shape.Edge) ->
    Fn.At(Shape.Edge,Shape.Edge,Graph.edge_code(Shape.Node,Shape.Edge,Shape.Node,Shape.Edge,Formula.binding(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Meta.discipline(p))),x,x):
  {==}

# [proof->req~clafer-mcs-metamodel~1]
def corrected_headmap() -> {MetaData.corrected(Shape.HeadMap{}) == True{} : Bool}:
  {==}

# [proof->req~clafer-mcs-metamodel~1]
def corrected_parentmap() -> {MetaData.corrected(Shape.ParentMap{}) == True{} : Bool}:
  {==}

# [proof->req~clafer-mcs-metamodel~1]
def corrected_drefmap() -> {MetaData.corrected(Shape.DrefMap{}) == True{} : Bool}:
  {==}

# [proof->req~clafer-mcs-metamodel~1]
def corrected_targetmap() -> {MetaData.corrected(Shape.TargetMap{}) == True{} : Bool}:
  {==}

# [proof->req~clafer-mcs-metamodel~1]
def corrected_supers() -> {MetaData.corrected(Shape.SuperS{}) == True{} : Bool}:
  {==}

# [proof->req~clafer-mcs-metamodel~1]
def corrected_superh() -> {MetaData.corrected(Shape.SuperH{}) == True{} : Bool}:
  {==}

# [proof->req~clafer-mcs-metamodel~1]
def corrected_supert() -> {MetaData.corrected(Shape.SuperT{}) == True{} : Bool}:
  {==}

# [proof->req~clafer-mcs-metamodel~1]
def ownership_headclass() -> ({MetaData.is_owned(Shape.HeadClass{}) == True{} : Bool} & {MetaData.corrected(Shape.HeadClass{}) == False{} : Bool}):
  ({==},{==})

# [proof->req~clafer-mcs-metamodel~1]
def ownership_formulas() -> ({MetaData.is_owned(Shape.Formulas{}) == True{} : Bool} & {MetaData.corrected(Shape.Formulas{}) == False{} : Bool}):
  ({==},{==})
