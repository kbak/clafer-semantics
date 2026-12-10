import Base
import ./Context.bend as Context
import ./Lists.bend as Lists
import ../../DPGraph/signature/Index.bend as Index

# Context and repeated scope/domain references remain distinct fields. This
# predicate checks resolution only; expression typing and full AST validity
# remain separate. Known is arbitrary, with no decidability assumption.
def binder_ids(binders: List<&2,Context.Binder>) -> List<&2,Context.BinderId>:
  match binders:
    case []: []
    case b <> rest: Context.binder_id(b) <> binder_ids(rest)

# [impl->req~clafer-constraint-boundary~1]
def Resolved(-known: Context.DeclId -> Type,+c: Context.Constraint) -> Type:
  known(Context.constraint_context(c)) &
  (Lists.All(Context.DeclId,known,Context.constraint_scope(c)) &
   (Lists.Nodup(Context.BinderId,binder_ids(Context.constraint_binders(c))) &
    Lists.All(Context.Binder,b => Lists.All(Context.DeclId,known,Context.binder_domain(b)),Context.constraint_binders(c))))

def Occurrence(c: Context.Constraint) -> Data:
  Lists.At(Context.DeclId,Context.constraint_scope(c))

def referenced(+c: Context.Constraint,i: Occurrence(c)) -> Context.DeclId:
  Lists.get(Context.DeclId,Context.constraint_scope(c),i)

# [proof->req~clafer-constraint-boundary~1]
def referenced_exact(+c: Context.Constraint,+i: Occurrence(c)) ->
    {List.get(&2,Context.DeclId,Context.constraint_scope(c),Index.value(List.length(&2,Context.DeclId,Context.constraint_scope(c)),i)) == Some{referenced(c,i)} : Maybe<&2,Context.DeclId>}:
  Lists.get_exact(Context.DeclId,Context.constraint_scope(c),i)

# [proof->req~clafer-constraint-boundary~1]
def every_reference(+c: Context.Constraint,+id: Context.DeclId,member: Lists.Member(Context.DeclId,id,Context.constraint_scope(c))) ->
    &i: Occurrence(c) -> {referenced(c,i) == id : Context.DeclId}:
  Lists.every_member(Context.DeclId,Context.constraint_scope(c),id,member)

# [proof->req~clafer-constraint-boundary~1]
def context_known(-known: Context.DeclId -> Type,+c: Context.Constraint,resolved: Resolved(known,c)) -> known(Context.constraint_context(c)):
  match resolved:
    case (context,rest): context

# [proof->req~clafer-constraint-boundary~1]
def scope_known(-known: Context.DeclId -> Type,+c: Context.Constraint,+i: Occurrence(c),resolved: Resolved(known,c)) -> known(referenced(c,i)):
  match resolved:
    case (context,(scope,rest)): Lists.all_at(Context.DeclId,Context.constraint_scope(c),known,i,scope)

# [proof->req~clafer-constraint-boundary~1]
def binders_unique(-known: Context.DeclId -> Type,+c: Context.Constraint,resolved: Resolved(known,c)) -> Lists.Nodup(Context.BinderId,binder_ids(Context.constraint_binders(c))):
  match resolved:
    case (context,(scope,(unique,domains))): unique

def binder_at(+c: Context.Constraint,i: Lists.At(Context.Binder,Context.constraint_binders(c))) -> Context.Binder:
  Lists.get(Context.Binder,Context.constraint_binders(c),i)

# [proof->req~clafer-constraint-boundary~1]
def domain_known(-known: Context.DeclId -> Type,+c: Context.Constraint,+i: Lists.At(Context.Binder,Context.constraint_binders(c)),
    +j: Lists.At(Context.DeclId,Context.binder_domain(binder_at(c,i))),resolved: Resolved(known,c)) ->
    known(Lists.get(Context.DeclId,Context.binder_domain(binder_at(c,i)),j)):
  match resolved:
    case (context,(scope,(unique,domains))):
      Lists.all_at(Context.DeclId,Context.binder_domain(binder_at(c,i)),known,j,
        Lists.all_at(Context.Binder,Context.constraint_binders(c),b => Lists.All(Context.DeclId,known,Context.binder_domain(b)),i,domains))
