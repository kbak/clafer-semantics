import Base
import ../disciplines/ArityContext.bend as Context
import ../reification/Tags.bend as Tags
import ../../DPGraph/semantic/Function.bend as Fn

# SoSyM §6.1.3 / Figure 21c: the source graph and vocabulary retain their
# distinct ambient tags. Embeddings do not require enumeration or equality tests.
# [impl->req~formalcd-metamodel-realization~1]
def code(-V: Data, -E: Data, -F: Data, -S: Data) -> Context.Code<Tags.Object<V,E,F,S>,S,V,E>:
  Context.Code{Fn.Code{Tags.symbol(V,E,F,S)},Fn.Code{Tags.vertex(V,E,F,S)},Fn.Code{Tags.arrow(V,E,F,S)}}

# [proof->req~formalcd-metamodel-realization~1]
def valid(-V: Data, -E: Data, -F: Data, -S: Data) -> Context.Valid(Tags.Object<V,E,F,S>,S,V,E,code(V,E,F,S)):
  (Tags.symbol_valid(V,E,F,S),(Tags.vertex_valid(V,E,F,S),Tags.arrow_valid(V,E,F,S)))
