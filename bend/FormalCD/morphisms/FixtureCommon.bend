import Base
import ../structure/Name.bend as Name
import ../structure/Metadata.bend as Metadata
import ../structure/Raw.bend as Raw
import ../structure/Arrow.bend as Arrow
import ../vocabulary/Code.bend as Vocabulary
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic

def empty_name(i: Empty) -> Name.Name:
  match i:

def empty_kind(i: Empty) -> Metadata.PredefinedKind:
  match i:

def registry() -> Metadata.Registry<Empty>:
  Metadata.Registry{Fn.Code{empty_name},Fn.Code{empty_kind}}

def class_name() -> Name.Name:
  Name.Name{"Class",{==}}

def map_name() -> Name.Name:
  Name.Name{"map",{==}}

def metadata(-V: Data, -E: Data, +class_name: Name.Name, +map_name: Name.Name) -> Metadata.Code<V,E,Empty>:
  Metadata.Code{Fn.Code{x => class_name},Fn.Code{x => map_name},Fn.Code{x => Metadata.NoPredefined{}},Fn.Code{x => Metadata.Bag{}}}

def is_inclusion(m: Metadata.Mode) -> Bool:
  match m:
    case Metadata.Ordinary{}: False{}
    case Metadata.Bag{}: False{}
    case Metadata.Inclusion{}: True{}

def is_ordinary(m: Metadata.Mode) -> Bool:
  match m:
    case Metadata.Ordinary{}: True{}
    case Metadata.Bag{}: False{}
    case Metadata.Inclusion{}: False{}

def bag_inclusion(eq: {Metadata.Bag{} == Metadata.Inclusion{} : Metadata.Mode}) -> Empty:
  Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion,Metadata.Bag{},Metadata.Inclusion{},eq))

def bag_ordinary(eq: {Metadata.Bag{} == Metadata.Ordinary{} : Metadata.Mode}) -> Empty:
  Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_ordinary,Metadata.Bag{},Metadata.Ordinary{},eq))

def naming(-V: Data, -E: Data, +cn: Name.Name, +mn: Name.Name) ->
    Metadata.Naming<V,E,Empty,registry(),metadata(V,E,cn,mn)>:
  Metadata.Naming{v => i => h => Logic.absurd(Metadata.CanonicalAt(V,E,Empty,registry(),metadata(V,E,cn,mn),v,i),i),
    v => h => i => eq => i,
    v => w => i => hv => hw => Logic.absurd({v == w : V},i),
    e => eq => Logic.absurd(Name.Same(mn,Name.inclusion()),bag_inclusion(eq))}

def defaults(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
             -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
             -V: Data, -E: Data, -vocabulary: Vocabulary.Code<S,A,R,include>, -shape: Graph.Shape<V,E>,
             -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type, +cn: Name.Name, +mn: Name.Name) ->
    Raw.Defaults<S,A,R,arity,include,V,E,Empty,vocabulary,shape,P,metadata(V,E,cn,mn)>:
  Raw.Defaults{e => eq => Logic.absurd(Diagram.Declared(S,A,R,arity,V,E,shape,P,include(Builtin.Inclusion{}),
      Arrow.inclusion(S,A,R,include,V,E,vocabulary,shape,e)),bag_inclusion(eq)),
    e => eq => Logic.absurd(Diagram.Declared(S,A,R,arity,V,E,shape,P,include(Builtin.SetValued{}),
      Arrow.set_valued(S,A,R,include,V,E,vocabulary,shape,e)),bag_ordinary(eq))}

# [proof->req~formalcd-examples~1]
def diagram(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
            -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
            -V: Data, -E: Data, -vocabulary: Vocabulary.Code<S,A,R,include>,
            object: Diagram.Object<S,A,R,V,E>, +cn: Name.Name, +mn: Name.Name) ->
    Raw.CD<S,A,R,arity,include,V,E,Empty,registry(),vocabulary>:
  match object:
    case Diagram.Object{shape,live,P,respects}:
      Raw.CD{Raw.Raw{Diagram.Object{shape,live,P,respects},metadata(V,E,cn,mn)},
        (naming(V,E,cn,mn),defaults(S,A,R,arity,include,V,E,vocabulary,shape,P,cn,mn))}
