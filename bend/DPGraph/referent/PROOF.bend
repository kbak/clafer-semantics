import Base
import ./Image.bend as Image
import ./Endpoint.bend as Endpoint
import ./Graph.bend as Used
import ./Declarations.bend as Declarations
import ./Fixture.bend as Fixture
import ./Models.bend as Models
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ../semantic/Semantics.bend as Semantics
import ../restriction/Model.bend as Model
import ../pushout/Bank.bend as Bank

import ./LAWS.bend as Laws

# [proof->req~dpgraph-referent-image~1]
def Laws.image_eq_forward(A,B,H,f,code,x,y,pair,same):
  Image.same_forward(A,B,H,f,code,x,y,pair,same)

# [proof->req~dpgraph-referent-image~1]
def Laws.image_eq_backward(A,B,H,f,code,labels,factor,injective,x,y,same):
  Image.same_backward(A,B,H,f,code,labels,factor,injective,x,y,same)

# [proof->req~dpgraph-referent-image~1]
def Laws.image_surjective(A,B,H,code,representatives,section):
  Image.surjective(A,B,H,code,representatives,section)

# [proof->req~dpgraph-referent-image~1]
def Laws.representative_independence(V,E,CV,CE,UV,end,fv,fe,vertices,live,labels,factor,injective,respects,x,y,same):
  Endpoint.label_respect(V,E,CV,CE,UV,end,fv,fe,vertices,live,labels,factor,injective,respects,x,y,same)

# [proof->req~dpgraph-referent-image~1]
def Laws.full_label(V,E,CV,CE,UV,UE,original,fv,fe,vertices,edges,inputs):
  Used.label_valid(V,E,CV,CE,UV,UE,original,fv,fe,vertices,edges,inputs)

# [proof->req~dpgraph-referent-image~1]
def Laws.used_endpoint_totality(V,E,CV,CE,UV,UE,original,vertices,edges,source_original,source_representatives,target_representatives,source_labels,target_labels):
  Used.shape_valid(V,E,CV,CE,UV,UE,original,vertices,edges,source_original,source_representatives,target_representatives,source_labels,target_labels)

# [proof->req~dpgraph-referent-image~1]
def Laws.vertex_surjection(V,CV,UV,fv,vertices,valid):
  Used.vertices_surjective(V,CV,UV,fv,vertices,valid)

# [proof->req~dpgraph-referent-image~1]
def Laws.arrow_surjection(E,CE,UE,fe,edges,valid):
  Used.arrows_surjective(E,CE,UE,fe,edges,valid)

# [proof->req~dpgraph-declaration-image~1]
def Laws.declaration_image(S,A,R,V,E,W,F,J,bank,map,p,b,member):
  Declarations.image_member(S,A,R,V,E,W,F,J,bank,map,p,b,member)

# [proof->req~dpgraph-declaration-image~1]
def Laws.declaration_hom(S,A,R,arity,V,E,W,F,J,source,target,bank,map,signature,valid,preservation_valid):
  Declarations.hom(S,A,R,arity,V,E,W,F,J,source,target,bank,map,signature,valid,preservation_valid)

# [proof->req~dpgraph-declaration-image~1]
def Laws.model_reflection(S,A,R,arity,V,E,W,F,U,G,J,source,target,meaning,bank,map,model,ext,bank_valid,holds):
  Declarations.reflect_holds(S,A,R,arity,V,E,W,F,U,G,J,source,target,meaning,bank,map,model,ext,bank_valid,holds)

# [proof->req~dpgraph-referent-image~1]
def Laws.candidate_exact():
  (v => {==},e => {==})

# [proof->req~dpgraph-referent-image~1]
def Laws.shared_referent():
  Fixture.shared_referent()

# [proof->req~dpgraph-referent-image~1]
def Laws.parallel_distinct(same):
  Fixture.parallel_distinct(same)

# [proof->req~dpgraph-referent-image~1]
def Laws.inconsistent_rejected(inc):
  Fixture.inconsistent_rejected(inc)

# [proof->req~dpgraph-referent-image~1]
def Laws.infinite_vertex_preimage(n):
  Fixture.vertex_preimage(n)

# [proof->req~dpgraph-referent-image~1]
def Laws.used_arrow_preimage(b):
  Fixture.arrow_preimage(b)

# [proof->req~dpgraph-declaration-image~1]
def Laws.repeated_declarations(copy,n):
  Models.repeated(copy,n)

# [proof->req~dpgraph-declaration-image~1]
def Laws.translated_collision(copy,n):
  Models.collision(copy,n)

# [proof->req~dpgraph-declaration-image~1]
def Laws.reflected_model():
  Models.reflected()

# [proof->req~dpgraph-declaration-image~1]
def Laws.restricted_model():
  Models.restricted()

# [proof->req~dpgraph-declaration-image~1]
def Laws.extra_obligation_preserving():
  Models.extra_hom()

# [proof->req~dpgraph-declaration-image~1]
def Laws.extra_obligation_rejected(holds):
  Models.extra_rejected(holds)

# [proof->req~dpgraph-declaration-image~1]
def Laws.observations():
  {==}

def main() -> List<Nat>:
  Models.observations()
