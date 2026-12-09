import Base
import ../../DPGraph/restriction/Model.bend as Model
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../vocabulary/Builtins.bend as Builtins
import ../vocabulary/Code.bend as Vocabulary
import ../vocabulary/Embed.bend as Embed
import ./Arrow.bend as Arrow
import ./Fixture.bend as Fixture
import ./Metadata.bend as Metadata
import ./Name.bend as Name
import ./Raw.bend as Raw
import ./Supported.bend as Supported
import ./LAWS.bend as Laws

# [proof->req~formalcd-declarations~1]
def Laws.candidate_binding(e):
  Fixture.original_binding(e)

# [proof->req~formalcd-naming~1]
def Laws.name_refl(name):
  Name.refl(name)

# [proof->req~formalcd-naming~1]
def Laws.name_sym(a,b,h):
  Name.sym(a,b,h)

# [proof->req~formalcd-naming~1]
def Laws.name_trans(a,b,c,h,k):
  Name.trans(a,b,c,h,k)

# [proof->req~formalcd-naming~1]
def Laws.metadata_canonical(V,E,Id,registry,code,naming,v,i,h):
  Metadata.canonical(V,E,Id,registry,code,naming,v,i,h)

# [proof->req~formalcd-naming~1]
def Laws.metadata_unreserved(V,E,Id,registry,code,naming,v,h,i,eq):
  Metadata.unreserved(V,E,Id,registry,code,naming,v,h,i,eq)

# [proof->req~formalcd-naming~1]
def Laws.metadata_unique(V,E,Id,registry,code,naming,v,w,i,hv,hw):
  Metadata.unique(V,E,Id,registry,code,naming,v,w,i,hv,hw)

# [proof->req~formalcd-naming~1]
def Laws.metadata_inclusion_named(V,E,Id,registry,code,naming,e,h):
  Metadata.inclusion_named(V,E,Id,registry,code,naming,e,h)

# [proof->req~formalcd-declarations~1]
def Laws.arrow_valid(V,E,shape,edge,live):
  Arrow.valid(V,E,shape,edge,live)

# [proof->req~formalcd-declarations~1]
def Laws.arrow_translated(V,E,W,F,source,target,map,edge,live):
  Arrow.translated(V,E,W,F,source,target,map,edge,live)

# [proof->req~formalcd-declarations~1]
def Laws.arrow_inclusion_valid(S,A,R,arity,include,V,E,code,shape,edge,at,live):
  Arrow.inclusion_valid(S,A,R,arity,include,V,E,code,shape,edge,at,live)

# [proof->req~formalcd-declarations~1]
def Laws.arrow_set_valued_valid(S,A,R,arity,include,V,E,code,shape,edge,at,live):
  Arrow.set_valued_valid(S,A,R,arity,include,V,E,code,shape,edge,at,live)

# [proof->req~formalcd-declarations~1]
def Laws.arrow_embedded_translated(X,Y,V,E,W,F,project,source,target,map,edge,project_live,map_live):
  Arrow.embedded_translated(X,Y,V,E,W,F,project,source,target,map,edge,project_live,map_live)

# [proof->req~formalcd-structure~1]
def Laws.raw_forget(S,A,R,arity,include,V,E,Id,registry,vocabulary,cd):
  Raw.forget(S,A,R,arity,include,V,E,Id,registry,vocabulary,cd)

# [proof->req~formalcd-examples~1]
def Laws.fixture_naming():
  Fixture.naming()

# [proof->req~formalcd-examples~1]
def Laws.fixture_defaults():
  Fixture.defaults()

# [proof->req~formalcd-examples~1]
def Laws.fixture_well_formed():
  Fixture.well_formed()

# [proof->req~formalcd-examples~1]
def Laws.fixture_diagram():
  Fixture.diagram()

# [proof->req~formalcd-examples~1]
def Laws.fixture_bag_no_default(member):
  Fixture.bag_no_default(member)

# [proof->req~formalcd-examples~1]
def Laws.fixture_authored_bag():
  Fixture.authored_bag()

# [proof->req~formalcd-examples~1]
def Laws.fixture_authored_total():
  Fixture.authored_total()

# [proof->req~formalcd-examples~1]
def Laws.fixture_candidate_valid(e):
  Fixture.candidate_valid(e)

# [proof->req~formalcd-examples~1]
def Laws.fixture_wrong_predefined_rejected(h):
  Fixture.wrong_predefined_rejected(h)

# [proof->req~formalcd-examples~1]
def Laws.fixture_reserved_user_rejected(h):
  Fixture.reserved_user_rejected(h)

# [proof->req~formalcd-examples~1]
def Laws.fixture_duplicate_rejected(h):
  Fixture.duplicate_rejected(h)

# [proof->req~formalcd-examples~1]
def Laws.fixture_wrong_inclusion_rejected(h):
  Fixture.wrong_inclusion_rejected(h)

# [proof->req~formalcd-examples~1]
def Laws.fixture_missing_inclusion(h):
  Fixture.missing_inclusion(h)

# [proof->req~formalcd-examples~1]
def Laws.fixture_missing_ordinary(h):
  Fixture.missing_ordinary(h)

# [proof->req~formalcd-examples~1]
def Laws.fixture_no_model(U,G,omega,model):
  Fixture.no_model(U,G,omega,model)

# [proof->req~formalcd-examples~1]
def Laws.fixture_repeated_names():
  Fixture.repeated_names()

# [proof->req~formalcd-examples~1]
def Laws.fixture_inclusion_names():
  Fixture.inclusion_names()

# [proof->req~formalcd-examples~1]
def Laws.fixture_infinite_names(n):
  Fixture.infinite_names(n)

# [proof->req~formalcd-examples~1]
def Laws.fixture_translated(e):
  Fixture.translated(e)

# [proof->req~formalcd-structure~1]
def Laws.scalar_zero():
  {==}

# [proof->req~formalcd-structure~1]
def Laws.scalar_before_surrogate():
  {==}

# [proof->req~formalcd-structure~1]
def Laws.scalar_surrogate_start():
  {==}

# [proof->req~formalcd-structure~1]
def Laws.scalar_surrogate_end():
  {==}

# [proof->req~formalcd-structure~1]
def Laws.scalar_after_surrogate():
  {==}

# [proof->req~formalcd-structure~1]
def Laws.scalar_last():
  {==}

# [proof->req~formalcd-structure~1]
def Laws.scalar_too_large():
  {==}

# [proof->req~formalcd-examples~1]
def Laws.observations():
  {==}

# [proof->req~formalcd-structure~1]
def Laws.supported_build(S,A,R,arity,include,V,E,Id,registry,code,vocabulary,diagram):
  Supported.build(S,A,R,arity,include,V,E,Id,registry,code,vocabulary,diagram)

# [proof->req~formalcd-structure~1]
def Laws.supported_split(S,A,R,arity,include,V,E,Id,registry,code,supported):
  Supported.split(S,A,R,arity,include,V,E,Id,registry,code,supported)

# [proof->req~formalcd-structure~1]
def Laws.supported_forget(S,A,R,arity,include,V,E,Id,registry,code,supported):
  Supported.forget(S,A,R,arity,include,V,E,Id,registry,code,supported)

# [proof->req~formalcd-structure~1]
def Laws.supported_fixture():
  Supported.build(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Nat,Fixture.Edge,Unit,Fixture.registry(),Builtins.code(),Builtins.valid(),Fixture.diagram())
