import Base
import ../../DPGraph/restriction/Fixture.bend as Models
import ../../DPGraph/restriction/Model.bend as Model
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Finite.bend as Finite
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Semantics.bend as Semantics
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../structure/Arrow.bend as Arrow
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../structure/Raw.bend as Raw
import ../structure/Supported.bend as Supported
import ../vocabulary/Builtins.bend as Builtins
import ../vocabulary/Code.bend as Vocabulary
import ../vocabulary/Extension.bend as Extension
import ./Candidate.bend as Candidate
import ./Category.bend as Category
import ./Fixture.bend as Fixture
import ./FixtureCommon.bend as Common
import ./FixtureLift.bend as Lift
import ./Hom.bend as Hom
import ./Metadata.bend as Preservation
import ./NegativeFixture.bend as NegativeFixture
import ./Reduct.bend as Reduct

law reduct_isolated:
  ({Fixture.model_vertex(Finite.Isolated{},Fixture.candidate()) == Finite.Isolated{} : Finite.Vertex})

law candidate_whole_map:
  (Graph.Same(Finite.Vertex,Bool,Finite.Vertex,Bool,Model.underlying(Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Finite.source_shape(),Lift.Lift(Finite.Source),Lift.Lift(Models.Meaning),Fixture.candidate()),Graph.compose(Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.collapse(),Finite.swap())))

law noninjective:
  ({Fixture.hom_edge(Finite.Source,Finite.Target,False{},Fixture.collapse()) == Fixture.hom_edge(Finite.Source,Finite.Target,True{},Fixture.collapse()) : Bool})

law metadata_identity:
  for -V: Data
  for -E: Data
  for -Id: Data
  for +metadata: Metadata.Code<V,E,Id>
  (Preservation.Preserves<V,E,V,E,Id,metadata,metadata,Graph.identity(V,E)>)

law metadata_compose:
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -U: Data
  for -G: Data
  for -Id: Data
  for +source: Metadata.Code<V,E,Id>
  for +middle: Metadata.Code<W,F,Id>
  for +target: Metadata.Code<U,G,Id>
  for +first: Graph.Code<V,E,W,F>
  for +second: Graph.Code<W,F,U,G>
  for f: Preservation.Preserves<V,E,W,F,Id,source,middle,first>
  for g: Preservation.Preserves<W,F,U,G,Id,middle,target,second>
  (Preservation.Preserves<V,E,U,G,Id,source,target,Graph.compose(V,E,W,F,U,G,first,second)>)

law hom_identity:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -Id: Data
  for +source: Graph.Shape<V,E>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for +metadata: Metadata.Code<V,E,Id>
  (Hom.Hom<S,A,R,arity,V,E,V,E,Id,source,source,P,P,metadata,metadata>)

law hom_compose:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -U: Data
  for -G: Data
  for -Id: Data
  for +source: Graph.Shape<V,E>
  for +middle: Graph.Shape<W,F>
  for +target: Graph.Shape<U,G>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type
  for -T: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for +source_metadata: Metadata.Code<V,E,Id>
  for +middle_metadata: Metadata.Code<W,F,Id>
  for +target_metadata: Metadata.Code<U,G,Id>
  for f: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,source_metadata,middle_metadata>
  for g: Hom.Hom<S,A,R,arity,W,F,U,G,Id,middle,target,Q,T,middle_metadata,target_metadata>
  (Hom.Hom<S,A,R,arity,V,E,U,G,Id,source,target,P,T,source_metadata,target_metadata>)

law hom_identity_between:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -include: Builtin.Symbol -> S
  for -V: Data
  for -E: Data
  for -Id: Data
  for -registry: Metadata.Registry<Id>
  for -vocabulary: Vocabulary.Code<S,A,R,include>
  for source: Supported.CD<S,A,R,arity,include,V,E,Id,registry,vocabulary>
  (Hom.Between(S,A,R,arity,include,V,E,V,E,Id,registry,vocabulary,source,source))

law hom_compose_between:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -include: Builtin.Symbol -> S
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -U: Data
  for -G: Data
  for -Id: Data
  for -registry: Metadata.Registry<Id>
  for -vocabulary: Vocabulary.Code<S,A,R,include>
  for source: Supported.CD<S,A,R,arity,include,V,E,Id,registry,vocabulary>
  for middle: Supported.CD<S,A,R,arity,include,W,F,Id,registry,vocabulary>
  for target: Supported.CD<S,A,R,arity,include,U,G,Id,registry,vocabulary>
  for f: Hom.Between(S,A,R,arity,include,V,E,W,F,Id,registry,vocabulary,source,middle)
  for g: Hom.Between(S,A,R,arity,include,W,F,U,G,Id,registry,vocabulary,middle,target)
  (Hom.Between(S,A,R,arity,include,V,E,U,G,Id,registry,vocabulary,source,target))

law category_refl:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -Id: Data
  for +source: Graph.Shape<V,E>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for +sm: Metadata.Code<V,E,Id>
  for +middle: Graph.Shape<W,F>
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type
  for +mm: Metadata.Code<W,F,Id>
  for f: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm>
  (Hom.Same(S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm,f,f))

law category_sym:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -Id: Data
  for +source: Graph.Shape<V,E>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for +sm: Metadata.Code<V,E,Id>
  for +middle: Graph.Shape<W,F>
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type
  for +mm: Metadata.Code<W,F,Id>
  for f: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm>
  for g: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm>
  for eq: Hom.Same(S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm,f,g)
  (Hom.Same(S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm,g,f))

law category_trans:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -Id: Data
  for +source: Graph.Shape<V,E>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for +sm: Metadata.Code<V,E,Id>
  for +middle: Graph.Shape<W,F>
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type
  for +mm: Metadata.Code<W,F,Id>
  for f: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm>
  for g: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm>
  for h: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm>
  for fg: Hom.Same(S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm,f,g)
  for gh: Hom.Same(S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm,g,h)
  (Hom.Same(S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm,f,h))

law category_ext_map:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -Id: Data
  for +source: Graph.Shape<V,E>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for +sm: Metadata.Code<V,E,Id>
  for +middle: Graph.Shape<W,F>
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type
  for +mm: Metadata.Code<W,F,Id>
  for f: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm>
  for g: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm>
  for eq: Graph.Same(V,E,W,F,Hom.code(S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm,f),Hom.code(S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm,g))
  (Hom.Same(S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm,f,g))

law category_ext_dp:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -Id: Data
  for +source: Graph.Shape<V,E>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for +sm: Metadata.Code<V,E,Id>
  for +middle: Graph.Shape<W,F>
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type
  for +mm: Metadata.Code<W,F,Id>
  for f: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm>
  for g: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm>
  for eq: Diagram.Same(S,A,R,arity,V,E,W,F,source,middle,P,Q,Hom.forget(S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm,f),Hom.forget(S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm,g))
  (Hom.Same(S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm,f,g))

law category_identity_left:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -Id: Data
  for +source: Graph.Shape<V,E>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for +sm: Metadata.Code<V,E,Id>
  for +middle: Graph.Shape<W,F>
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type
  for +mm: Metadata.Code<W,F,Id>
  for f: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm>
  (Hom.Same(S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm,Hom.compose(S,A,R,arity,V,E,V,E,W,F,Id,source,source,middle,P,P,Q,sm,sm,mm,Hom.identity(S,A,R,arity,V,E,Id,source,P,sm),f),f))

law category_identity_right:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -Id: Data
  for +source: Graph.Shape<V,E>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for +sm: Metadata.Code<V,E,Id>
  for +middle: Graph.Shape<W,F>
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type
  for +mm: Metadata.Code<W,F,Id>
  for f: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm>
  (Hom.Same(S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm,Hom.compose(S,A,R,arity,V,E,W,F,W,F,Id,source,middle,middle,P,Q,Q,sm,mm,mm,f,Hom.identity(S,A,R,arity,W,F,Id,middle,Q,mm)),f))

law category_associative:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -U: Data
  for -G: Data
  for -X: Data
  for -Y: Data
  for -Id: Data
  for +source: Graph.Shape<V,E>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for +sm: Metadata.Code<V,E,Id>
  for +middle: Graph.Shape<W,F>
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type
  for +mm: Metadata.Code<W,F,Id>
  for +target: Graph.Shape<U,G>
  for -T: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for +tm: Metadata.Code<U,G,Id>
  for +last: Graph.Shape<X,Y>
  for -L: @p: S -> @b: Graph.Code<A(p),R(p),X,Y> -> Type
  for +lm: Metadata.Code<X,Y,Id>
  for f: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm>
  for g: Hom.Hom<S,A,R,arity,W,F,U,G,Id,middle,target,Q,T,mm,tm>
  for h: Hom.Hom<S,A,R,arity,U,G,X,Y,Id,target,last,T,L,tm,lm>
  (Hom.Same(S,A,R,arity,V,E,X,Y,Id,source,last,P,L,sm,lm,Hom.compose(S,A,R,arity,V,E,U,G,X,Y,Id,source,target,last,P,T,L,sm,tm,lm,Hom.compose(S,A,R,arity,V,E,W,F,U,G,Id,source,middle,target,P,Q,T,sm,mm,tm,f,g),h),Hom.compose(S,A,R,arity,V,E,W,F,X,Y,Id,source,middle,last,P,Q,L,sm,mm,lm,f,Hom.compose(S,A,R,arity,W,F,U,G,X,Y,Id,middle,target,last,Q,T,L,mm,tm,lm,g,h))))

law category_forget_identity:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -Id: Data
  for +source: Graph.Shape<V,E>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for +sm: Metadata.Code<V,E,Id>
  (Diagram.Same(S,A,R,arity,V,E,V,E,source,source,P,P,Hom.forget(S,A,R,arity,V,E,V,E,Id,source,source,P,P,sm,sm,Hom.identity(S,A,R,arity,V,E,Id,source,P,sm)),Diagram.identity(S,A,R,arity,V,E,source,P)))

law category_forget_compose:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -U: Data
  for -G: Data
  for -Id: Data
  for +source: Graph.Shape<V,E>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for +sm: Metadata.Code<V,E,Id>
  for +middle: Graph.Shape<W,F>
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type
  for +mm: Metadata.Code<W,F,Id>
  for +target: Graph.Shape<U,G>
  for -T: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for +tm: Metadata.Code<U,G,Id>
  for f: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm>
  for g: Hom.Hom<S,A,R,arity,W,F,U,G,Id,middle,target,Q,T,mm,tm>
  (Diagram.Same(S,A,R,arity,V,E,U,G,source,target,P,T,Hom.forget(S,A,R,arity,V,E,U,G,Id,source,target,P,T,sm,tm,Hom.compose(S,A,R,arity,V,E,W,F,U,G,Id,source,middle,target,P,Q,T,sm,mm,tm,f,g)),Diagram.compose(S,A,R,arity,V,E,W,F,U,G,source,middle,target,P,Q,T,Hom.forget(S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm,f),Hom.forget(S,A,R,arity,W,F,U,G,Id,middle,target,Q,T,mm,tm,g))))

law reduct_reduct:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -U: Data
  for -G: Data
  for -Id: Data
  for +source: Graph.Shape<V,E>
  for +target: Graph.Shape<W,F>
  for +omega: Graph.Shape<U,G>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type
  for -source_metadata: Metadata.Code<V,E,Id>
  for -target_metadata: Metadata.Code<W,F,Id>
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for f: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,target,P,Q,source_metadata,target_metadata>
  for m: Model.Model<S,A,R,arity,W,F,U,G,target,omega,Q,meaning>
  (Model.Model<S,A,R,arity,V,E,U,G,source,omega,P,meaning>)

law reduct_interpreted:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -U: Data
  for -G: Data
  for -Id: Data
  for +source: Graph.Shape<V,E>
  for +target: Graph.Shape<W,F>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type
  for -source_metadata: Metadata.Code<V,E,Id>
  for -target_metadata: Metadata.Code<W,F,Id>
  for f: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,target,P,Q,source_metadata,target_metadata>
  for interpretation: Semantics.Interpretation<S,A,R,U,G>
  for m: Reduct.Models(S,A,R,arity,W,F,U,G,target,Q,interpretation)
  (Reduct.Models(S,A,R,arity,V,E,U,G,source,P,interpretation))

law reduct_map:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -U: Data
  for -G: Data
  for -Id: Data
  for +source: Graph.Shape<V,E>
  for +target: Graph.Shape<W,F>
  for +omega: Graph.Shape<U,G>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type
  for -source_metadata: Metadata.Code<V,E,Id>
  for -target_metadata: Metadata.Code<W,F,Id>
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for f: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,target,P,Q,source_metadata,target_metadata>
  for m: Model.Model<S,A,R,arity,W,F,U,G,target,omega,Q,meaning>
  (Graph.Same(V,E,U,G, Model.underlying(S,A,R,arity,V,E,U,G,source,omega,P,meaning,Reduct.reduct(S,A,R,arity,V,E,W,F,U,G,Id,source,target,omega,P,Q,source_metadata,target_metadata,meaning,f,m)), Graph.compose(V,E,W,F,U,G,Hom.code(S,A,R,arity,V,E,W,F,Id,source,target,P,Q,source_metadata,target_metadata,f), Model.underlying(S,A,R,arity,W,F,U,G,target,omega,Q,meaning,m))))

law reduct_identity:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -U: Data
  for -G: Data
  for -Id: Data
  for +source: Graph.Shape<V,E>
  for +omega: Graph.Shape<U,G>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for +metadata: Metadata.Code<V,E,Id>
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for m: Model.Model<S,A,R,arity,V,E,U,G,source,omega,P,meaning>
  (Model.Same(S,A,R,arity,V,E,U,G,source,omega,P,meaning, Reduct.reduct(S,A,R,arity,V,E,V,E,U,G,Id,source,source,omega,P,P,metadata,metadata,meaning,Hom.identity(S,A,R,arity,V,E,Id,source,P,metadata),m),m))

law reduct_composition:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -X: Data
  for -Y: Data
  for -U: Data
  for -G: Data
  for -Id: Data
  for +source: Graph.Shape<V,E>
  for +middle: Graph.Shape<W,F>
  for +target: Graph.Shape<X,Y>
  for +omega: Graph.Shape<U,G>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type
  for -T: @p: S -> @b: Graph.Code<A(p),R(p),X,Y> -> Type
  for +sm: Metadata.Code<V,E,Id>
  for +mm: Metadata.Code<W,F,Id>
  for +tm: Metadata.Code<X,Y,Id>
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for f: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm>
  for g: Hom.Hom<S,A,R,arity,W,F,X,Y,Id,middle,target,Q,T,mm,tm>
  for m: Model.Model<S,A,R,arity,X,Y,U,G,target,omega,T,meaning>
  (Model.Same(S,A,R,arity,V,E,U,G,source,omega,P,meaning, Reduct.reduct(S,A,R,arity,V,E,X,Y,U,G,Id,source,target,omega,P,T,sm,tm,meaning, Hom.compose(S,A,R,arity,V,E,W,F,X,Y,Id,source,middle,target,P,Q,T,sm,mm,tm,f,g),m), Reduct.reduct(S,A,R,arity,V,E,W,F,U,G,Id,source,middle,omega,P,Q,sm,mm,meaning,f, Reduct.reduct(S,A,R,arity,W,F,X,Y,U,G,Id,middle,target,omega,Q,T,mm,tm,meaning,g,m))))

law fixture_source:
  (Supported.CD<Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),Extension.include(Unit),Finite.Vertex,Bool,Empty,Common.registry(),Extension.code(Unit,Finite.Vertices,Finite.Arrows)>)

law fixture_target:
  (Supported.CD<Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),Extension.include(Unit),Finite.Vertex,Bool,Empty,Common.registry(),Extension.code(Unit,Finite.Vertices,Finite.Arrows)>)

law fixture_final:
  (Supported.CD<Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),Extension.include(Unit),Finite.Vertex,Bool,Empty,Common.registry(),Extension.code(Unit,Finite.Vertices,Finite.Arrows)>)

law fixture_collapse:
  (Hom.Between(Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),Extension.include(Unit),Finite.Vertex,Bool,Finite.Vertex,Bool,Empty, Common.registry(),Extension.code(Unit,Finite.Vertices,Finite.Arrows),Fixture.source(),Fixture.target()))

law fixture_swap:
  (Hom.Between(Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),Extension.include(Unit),Finite.Vertex,Bool,Finite.Vertex,Bool,Empty, Common.registry(),Extension.code(Unit,Finite.Vertices,Finite.Arrows),Fixture.target(),Fixture.final()))

law fixture_composite:
  (Hom.Between(Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),Extension.include(Unit),Finite.Vertex,Bool,Finite.Vertex,Bool,Empty, Common.registry(),Extension.code(Unit,Finite.Vertices,Finite.Arrows),Fixture.source(),Fixture.final()))

law fixture_interpretation:
  (Semantics.Interpretation<Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Finite.Vertex,Bool>)

law fixture_restricted:
  (Model.Model<Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),Finite.Vertex,Bool,Finite.Vertex,Bool, Finite.source_shape(),Finite.source_shape(),Lift.Lift(Finite.Source),Lift.Lift(Models.Meaning)>)

law fixture_alternative:
  (Model.Model<Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),Finite.Vertex,Bool,Finite.Vertex,Bool, Finite.source_shape(),Finite.source_shape(),Lift.Lift(Finite.Source),Lift.Lift(Models.Meaning)>)

law fixture_identity_not_model:
  for h: Model.IsModel(Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,Lift.extra()),
    Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Lift.Lift(Finite.Source),Lift.Lift(Models.Meaning),Graph.identity(Finite.Vertex,Bool))
  (Empty)

law negativefixture_diagram:
  for +cn: Name.Name
  for +mn: Name.Name
  (Supported.CD<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Unit,Unit,Empty,Common.registry(),Builtins.code()>)

law negativefixture_dp:
  (Diagram.Hom<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Unit,Unit,Unit,Unit,NegativeFixture.point(),NegativeFixture.point(),NegativeFixture.All,NegativeFixture.All>)

law negativefixture_changed_class:
  for f: Hom.Between(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Unit,Unit,Unit,Unit,Empty,Common.registry(),Builtins.code(),NegativeFixture.diagram(NegativeFixture.a(),NegativeFixture.a()),NegativeFixture.diagram(NegativeFixture.b(),NegativeFixture.a()))
  (Empty)

law negativefixture_changed_map:
  for f: Hom.Between(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Unit,Unit,Unit,Unit,Empty,Common.registry(),Builtins.code(),NegativeFixture.diagram(NegativeFixture.a(),NegativeFixture.a()),NegativeFixture.diagram(NegativeFixture.a(),NegativeFixture.b()))
  (Empty)

law negativefixture_mode_diagram:
  for +mode: Metadata.Mode
  (Supported.CD<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Unit,Unit,Empty,Common.registry(),Builtins.code()>)

law negativefixture_mode_preserved:
  for +source: Metadata.Mode
  for +target: Metadata.Mode
  for f: Hom.Between(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Unit,Unit,Unit,Unit,Empty,Common.registry(),Builtins.code(),NegativeFixture.mode_diagram(source),NegativeFixture.mode_diagram(target))
  ({target == source : Metadata.Mode})

law negativefixture_bag_to_ordinary:
  for f: Hom.Between(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Unit,Unit,Unit,Unit,Empty,Common.registry(),Builtins.code(),NegativeFixture.mode_diagram(Metadata.Bag{}),NegativeFixture.mode_diagram(Metadata.Ordinary{}))
  (Empty)

law negativefixture_ordinary_to_inclusion:
  for f: Hom.Between(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Unit,Unit,Unit,Unit,Empty,Common.registry(),Builtins.code(),NegativeFixture.mode_diagram(Metadata.Ordinary{}),NegativeFixture.mode_diagram(Metadata.Inclusion{}))
  (Empty)

law negativefixture_annotated_diagram:
  for +annotation: Metadata.Annotation<Bool>
  (Supported.CD<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Unit,Empty,Bool,NegativeFixture.registry(),Builtins.code()>)

law negativefixture_annotated_dp:
  (Diagram.Hom<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Unit,Empty,Unit,Empty,NegativeFixture.empty_shape(),NegativeFixture.empty_shape(),NegativeFixture.EmptyAll,NegativeFixture.EmptyAll>)

law negativefixture_annotations_preserved:
  for +source: Metadata.Annotation<Bool>
  for +target: Metadata.Annotation<Bool>
  for f: Hom.Between(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Unit,Empty,Unit,Empty,Bool,NegativeFixture.registry(),Builtins.code(),NegativeFixture.annotated_diagram(source),NegativeFixture.annotated_diagram(target))
  ({target == source : Metadata.Annotation<Bool>})

law negativefixture_changed_identifier:
  for f: Hom.Between(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Unit,Empty,Unit,Empty,Bool,NegativeFixture.registry(),Builtins.code(),NegativeFixture.annotated_diagram(Metadata.Predefined{False{}}),NegativeFixture.annotated_diagram(Metadata.Predefined{True{}}))
  (Empty)

law negativefixture_missing_annotation:
  for f: Hom.Between(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Unit,Empty,Unit,Empty,Bool,NegativeFixture.registry(),Builtins.code(),NegativeFixture.annotated_diagram(Metadata.NoPredefined{}),NegativeFixture.annotated_diagram(Metadata.Predefined{True{}}))
  (Empty)

law observations:
  ({Fixture.main() == [0n,0n,1n,2n,1n] : List<&2,Nat>})
