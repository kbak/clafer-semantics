import Base
import ./Scope.bend as Scope
import ./Expr.bend as Expr
import ./Path.bend as Path
import ./Constraint.bend as Constraint
import ../constraint_support/Support.bend as Support
import ../constraint_support/Widen.bend as Widen
import ../constraint_support/Source.bend as SupportSource
import ../constraint_support/Fixture.bend as SupportFixture
import ../syntax/Context.bend as Context
import ../syntax/Traversal.bend as Traversal
import ../../FormalCD/integer/Integer.bend as Z
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/signature/Index.bend as Index

# Typed core constraint witnesses from Clafer.Constraints.Examples over
# Clafer.Examples.sample (5-vertex, 7-map support and 2-vertex integer support).
def ast() -> Traversal.AST:
  SupportSource.ast()

def support() -> Support.Support:
  SupportSource.support()

def int_support() -> Support.Support:
  SupportSource.int_support()

def v0() -> Index.At(5n):
  SupportSource.v0()

def v1() -> Index.At(5n):
  SupportSource.v1()

def v2() -> Index.At(5n):
  SupportSource.v2()

def v3() -> Index.At(5n):
  SupportSource.v3()

def v4() -> Index.At(5n):
  SupportSource.v4()

def e0() -> Index.At(7n):
  SupportSource.e0()

def e1() -> Index.At(7n):
  SupportSource.e1()

def e2() -> Index.At(7n):
  SupportSource.e2()

def e3() -> Index.At(7n):
  SupportSource.e3()

def e4() -> Index.At(7n):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}

def e6() -> Index.At(7n):
  SupportSource.e6()

def navigation(+ctx: List<&2,Scope.Local<support()>>) ->
    Expr.Expr<support(),ctx,Scope.CollectionTy{Scope.Objects{v3()}}>:
  Expr.image_expr(support(),ctx,v1(),v3(),
    Expr.this_expr(support(),ctx),
    Expr.map_expr(support(),ctx,e1()))

def inherited_navigation(+ctx: List<&2,Scope.Local<support()>>) ->
    Expr.Expr<support(),ctx,Scope.CollectionTy{Scope.Objects{v3()}}>:
  Expr.image_expr(support(),ctx,v2(),v3(),
    Expr.widen_objects_expr(support(),ctx,v1(),v2(),SupportFixture.inherited_widen(),Expr.this_expr(support(),ctx)),
    Expr.map_expr(support(),ctx,e2()))

def composed() -> Expr.Expr<support(),[],Scope.CollectionTy{Scope.Relation{v0(),v3()}}>:
  Expr.join_expr(support(),[],v0(),v1(),v3(),
    Expr.map_expr(support(),[],e0()),
    Expr.map_expr(support(),[],e1()))

def inherited_join() -> Expr.Expr<support(),[],Scope.CollectionTy{Scope.Relation{v0(),v3()}}>:
  Expr.join_expr(support(),[],v0(),v2(),v3(),
    Expr.widen_relation_expr(support(),[],v0(),v1(),v0(),v2(),
      Widen.widen_refl(support(),v0()),
      SupportFixture.inherited_widen(),
      Expr.map_expr(support(),[],e0())),
    Expr.map_expr(support(),[],e2()))

def compatible_union() -> Expr.Expr<support(),[],Scope.CollectionTy{Scope.Relation{v2(),v3()}}>:
  Expr.set_op_expr(support(),[],Expr.UnionOp{},Scope.Relation{v2(),v3()},
    Expr.widen_relation_expr(support(),[],v1(),v3(),v2(),v3(),
      SupportFixture.inherited_widen(),
      Widen.widen_refl(support(),v3()),
      Expr.map_expr(support(),[],e1())),
    Expr.map_expr(support(),[],e2()))

def duplicate_identity() -> Expr.Expr<support(),[],Scope.CollectionTy{Scope.Objects{v4()}}>:
  Expr.widen_objects_expr(support(),[],v3(),v4(),
    SupportFixture.duplicate_id_widen(),
    navigation([]))

def empty_objects() -> Expr.Expr<support(),[],Scope.CollectionTy{Scope.Objects{v4()}}>:
  Expr.empty_expr(support(),[],Scope.Objects{v4()})

def global_extent() -> Expr.Expr<support(),[],Scope.CollectionTy{Scope.Objects{v2()}}>:
  Expr.extent_expr(support(),[],v2())

# [impl->req~clafer-integer-extraction~1]
def integer_extraction() -> Expr.Expr<int_support(),[],Scope.IntegerTy{}>:
  Expr.integer_of_expr(int_support(),[],Index.NextIndex{Index.ZeroIndex{}},{==},
    Expr.extent_expr(int_support(),[],Index.NextIndex{Index.ZeroIndex{}}))

def binder_b() -> Scope.Local<support()>:
  Scope.Local{Context.BinderId{10n},Name.Name{"x",{==}},v3()}

def binder_inner() -> Scope.Local<support()>:
  Scope.Local{Context.BinderId{11n},Name.Name{"x",{==}},v3()}

def nested_ctx() -> List<&2,Scope.Local<support()>>:
  [binder_inner(),binder_b()]

def inner_var() -> Scope.Var<support(),nested_ctx(),v3()>:
  Scope.var_here(support(),binder_inner(),[binder_b()])

def outer_var() -> Scope.Var<support(),nested_ctx(),v3()>:
  Scope.var_there(support(),binder_inner(),[binder_b()],v3(),
    Scope.var_here(support(),binder_b(),[]))

def quantified() -> Expr.Expr<support(),[],Scope.BooleanTy{}>:
  Expr.all_expr(support(),[],binder_b(),{==},
    navigation([]),
    Expr.subset_expr(support(),[binder_b()],Scope.Objects{v3()},
      Expr.var_expr(support(),[binder_b()],v3(),Scope.var_here(support(),binder_b(),[])),
      navigation([binder_b()])))

def nested_with_rhs(rhs: Scope.Var<support(),nested_ctx(),v3()>) ->
    Expr.Expr<support(),[],Scope.BooleanTy{}>:
  Expr.all_expr(support(),[],binder_b(),{==},
    navigation([]),
    Expr.all_expr(support(),[binder_b()],binder_inner(),{==},
      Expr.var_expr(support(),[binder_b()],v3(),Scope.var_here(support(),binder_b(),[])),
      Expr.equal_expr(support(),nested_ctx(),Scope.CollectionTy{Scope.Objects{v3()}},
        Expr.var_expr(support(),nested_ctx(),v3(),inner_var()),
        Expr.var_expr(support(),nested_ctx(),v3(),rhs))))

def nested() -> Expr.Expr<support(),[],Scope.BooleanTy{}>:
  nested_with_rhs(outer_var())

def numeric_constraint() -> Expr.Expr<support(),[],Scope.BooleanTy{}>:
  Expr.and_expr(support(),[],
    Expr.less_expr(support(),[],
      Expr.arithmetic_expr(support(),[],Expr.AddOp{},
        Expr.cardinality_expr(support(),[],Scope.Objects{v3()},navigation([])),
        Expr.integer_expr(support(),[],Z.Nonnegative{1n})),
      Expr.integer_expr(support(),[],Z.Nonnegative{3n})),
    Expr.equal_expr(support(),[],Scope.IntegerTy{},
      Expr.arithmetic_expr(support(),[],Expr.SubtractOp{},
        Expr.integer_expr(support(),[],Z.Nonnegative{3n}),
        Expr.integer_expr(support(),[],Z.Nonnegative{1n})),
      Expr.integer_expr(support(),[],Z.Nonnegative{2n})))

def collection_constraint() -> Expr.Expr<support(),[],Scope.BooleanTy{}>:
  Expr.and_expr(support(),[],
    Expr.some_expr(support(),[],Scope.Objects{v3()},
      Expr.set_op_expr(support(),[],Expr.IntersectionOp{},Scope.Objects{v3()},navigation([]),navigation([]))),
    Expr.and_expr(support(),[],
      Expr.no_expr(support(),[],Scope.Objects{v3()},
        Expr.set_op_expr(support(),[],Expr.DifferenceOp{},Scope.Objects{v3()},navigation([]),navigation([]))),
      Expr.and_expr(support(),[],
        Expr.one_expr(support(),[],Scope.Objects{v3()},navigation([])),
        Expr.lone_expr(support(),[],Scope.Objects{v3()},
          Expr.set_op_expr(support(),[],Expr.UnionOp{},Scope.Objects{v3()},navigation([]),navigation([]))))))

def relation_constraint() -> Expr.Expr<support(),[],Scope.BooleanTy{}>:
  Expr.and_expr(support(),[],
    Expr.subset_expr(support(),[],Scope.Relation{v1(),v3()},
      Expr.set_op_expr(support(),[],Expr.IntersectionOp{},Scope.Relation{v1(),v3()},
        Expr.map_expr(support(),[],e1()),
        Expr.map_expr(support(),[],e6())),
      Expr.map_expr(support(),[],e1())),
    Expr.not_expr(support(),[],
      Expr.equal_expr(support(),[],Scope.IntegerTy{},
        Expr.cardinality_expr(support(),[],Scope.Relation{v1(),v3()},
          Expr.set_op_expr(support(),[],Expr.DifferenceOp{},Scope.Relation{v1(),v3()},
            Expr.map_expr(support(),[],e1()),
            Expr.map_expr(support(),[],e6()))),
        Expr.integer_expr(support(),[],Z.Nonnegative{1n}))))

def sample_path() -> Path.Path<support(),v1(),v3()>:
  Path.path_cons(support(),v1(),v3(),e4(),{==},
    Path.path_cons(support(),v0(),v3(),e0(),{==},
      Path.path_cons(support(),v1(),v3(),e1(),{==},
        Path.path_nil(support(),v3()))))

def path_navigation() -> Expr.Expr<support(),[],Scope.CollectionTy{Scope.Objects{v3()}}>:
  Path.navigate(support(),[],v1(),v3(),sample_path(),Expr.this_expr(support(),[]))

def boundary() -> Context.Constraint:
  SupportSource.boundary()

def external_boundary() -> Context.Constraint:
  SupportSource.external_boundary()

def two_binder_boundary() -> Context.Constraint:
  Context.Constraint{22n,Context.DeclId{7n},
    [Context.DeclId{2n},Context.DeclId{2n},Context.DeclId{6n},Context.DeclId{7n},Context.DeclId{0n}],
    [SupportSource.binder_x(),
     Context.Binder{Context.BinderId{11n},Name.Name{"x",{==}},[Context.DeclId{2n}]}]}

# [impl->req~clafer-core-typing~1]
def constraint() -> Constraint.Constraint:
  Constraint.Constraint{support(),[],quantified()}

def nested_constraint() -> Constraint.Constraint:
  Constraint.Constraint{support(),[],nested()}

def external_constraint() -> Constraint.Constraint:
  Constraint.Constraint{
    support(),
    [binder_b()],
    Expr.some_expr(support(),[binder_b()],Scope.Objects{v3()},
      Expr.var_expr(support(),[binder_b()],v3(),Scope.var_here(support(),binder_b(),[])))}

def external_domains() -> Constraint.Domains<support(),nested_ctx()>:
  Constraint.domains_cons(support(),binder_inner(),[binder_b()],
    Constraint.domains_cons(support(),binder_b(),[],
      Constraint.domains_nil(support()),
      {==},
      navigation([])),
    {==},
    Expr.var_expr(support(),[binder_b()],v3(),Scope.var_here(support(),binder_b(),[])))
