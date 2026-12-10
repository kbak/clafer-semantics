import Base
import ./Lookup.bend as Lookup
import ./Input.bend as CompileInput
import ./Family.bend as CompileFamily
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Lists.bend as Lists
import ../syntax/Resolution.bend as SyntaxResolution
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../shape/Roles.bend as Local
import ../shape/Slots.bend as Slots
import ../shape_diagram/Names.bend as Names
import ../mcs_origins/Registry.bend as Registry
import ../mcs_family/Reference.bend as FamilyRef
import ../mcs_family/Family.bend as Family
import ../mcs_family/WellFormed.bend as FamWF
import ../mcs_family/Occurrence.bend as FamOcc
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/Cojoining.bend as Cojoining
import ../mcs_family/Canonical.bend as Canonical
import ../mcs_labels/Code.bend as Labels
import ../mcs_labels/Expected.bend as Expected
import ../mcs_labels/Naming.bend as Naming
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../FormalCD/structure/Name.bend as Name

# SoSyM §6.2.4 and Table 8: canonical roles, labels, complete Naming discipline and identity/sharing laws.

def ordinary_map_name(+ast: Traversal.AST, +c: Occurrence.At(ast), tag: Local.MapRole) -> Name.Name:
  match tag:
    case Local.HeadArrow{}: Syntax.name(Occurrence.declaration(ast,c))
    case Local.ParentArrow{}: Name.Name{"parent",{==}}
    case Local.DereferenceArrow{}: Name.Name{"dref",{==}}
    case Local.TargetArrow{}: Names.target(Syntax.name(Occurrence.declaration(ast,c)))

def map_name_at(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    m: FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>) -> Name.Name:
  match m:
    case FamOcc.Ordinary{c,map_box}:
      +c: Occurrence.At(ast) = c
      +map_box: Family.Maps(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c) = map_box
      ordinary_map_name(ast,c,Expected.role(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c,map_box))
    case FamOcc.Inclusion{c,slot}:
      Name.inclusion()

# [impl->req~clafer-compile-structure~1]
def labels_code(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast)) ->
    Labels.Code<Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Context.DeclId,FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>:
  Labels.Code{
    Fn.Code{c => Lookup.source_id(ast,c)},
    Fn.Code{m => m},
    Fn.Code{c => Syntax.name(Occurrence.declaration(ast,c))},
    Fn.Code{m => map_name_at(ast,root_fallback,m)}
  }

def labels_live(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast)) ->
    Fn.Realizes(Labels.Role(Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>),
      Name.Name,
      Labels.labels(Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Context.DeclId,FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        labels_code(ast,root_fallback))):
  Labels.live(Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Context.DeclId,FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    labels_code(ast,root_fallback),
    c => (Syntax.name(Occurrence.declaration(ast,c)),{==}),
    m => (map_name_at(ast,root_fallback,m),{==}))

def ordinary_map_text(+ast: Traversal.AST, +c: Occurrence.At(ast), +tag: Local.MapRole) ->
    {Name.text(ordinary_map_name(ast,c,tag)) ==
      Expected.value(tag,Name.text(Syntax.name(Occurrence.declaration(ast,c)))) : String}:
  match tag:
    case Local.HeadArrow{}: {==}
    case Local.ParentArrow{}: {==}
    case Local.DereferenceArrow{}: {==}
    case Local.TargetArrow{}: Names.target_text(Syntax.name(Occurrence.declaration(ast,c)))

def ordinary_at_tag(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +c: Occurrence.At(ast),
    +map_box: Family.Maps(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c),
    +tag: Local.MapRole,
    hrole: Expected.RoleAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c,map_box,tag)) ->
    Expected.OrdinaryAt(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompileFamily.family_code(ast,root_fallback),
      CompileFamily.roles_code(ast,root_fallback),
      labels_code(ast,root_fallback),c,map_box,tag):
  Equal.trans(String,
    Name.text(ordinary_map_name(ast,c,Expected.role(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c,map_box))),
    Name.text(ordinary_map_name(ast,c,tag)),
    Expected.value(tag,Name.text(Syntax.name(Occurrence.declaration(ast,c)))),
    Equal.cong(Local.MapRole,String,r => Name.text(ordinary_map_name(ast,c,r)),
      Expected.role(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c,map_box),tag,hrole),
    ordinary_map_text(ast,c,tag))

def ordinary_naming_at(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), +c: Occurrence.At(ast)) ->
    Naming.Ordinary<Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompileFamily.family_code(ast,root_fallback),
      CompileFamily.roles_code(ast,root_fallback),
      labels_code(ast,root_fallback),c>:
  Naming.Ordinary{
    m => hr => ordinary_at_tag(ast,root_fallback,c,m,Local.HeadArrow{},hr),
    m => hr => ordinary_at_tag(ast,root_fallback,c,m,Local.ParentArrow{},hr),
    m => hr => ordinary_at_tag(ast,root_fallback,c,m,Local.DereferenceArrow{},hr),
    m => hr => ordinary_at_tag(ast,root_fallback,c,m,Local.TargetArrow{},hr)
  }

# Decidable certification of root_name.
def root_entry_origin_ok(+entry: Traversal.Located, orig: Syntax.Origin) -> Bool:
  match orig:
    case Syntax.SyntheticRoot{}: Lookup.str_eq(Name.text(Syntax.name(Traversal.declaration(entry))),"Sing")
    case Syntax.Primitive{d}: True{}
    case Syntax.User{}: True{}

def root_entry_ok(+entry: Traversal.Located) -> Bool:
  root_entry_origin_ok(entry,Syntax.origin(Traversal.declaration(entry)))

def root_names_ok(+xs: List<&2,Traversal.Located>) -> Bool:
  match xs:
    case []: True{}
    case x <> rest: Bool.and(root_entry_ok(x),root_names_ok(rest))

def root_find_step(+x: Traversal.Located, +rest: List<&2,Traversal.Located>,
    +b: Bool, hb: {root_entry_ok(x) == b : Bool},
    rec: Either<{root_names_ok(rest) == True{} : Bool},
      (&j: Lists.At(Traversal.Located,rest) -> {root_entry_ok(Lists.get(Traversal.Located,rest,j)) == False{} : Bool})>) ->
    Either<{root_names_ok(x <> rest) == True{} : Bool},
      (&i: Lists.At(Traversal.Located,x <> rest) -> {root_entry_ok(Lists.get(Traversal.Located,x <> rest,i)) == False{} : Bool})>:
  match b:
    case False{}: Inr{(Index.ZeroIndex{},hb)}
    case True{}:
      match rec:
        case Inl{hok}: Inl{Lookup.and_join(root_entry_ok(x),root_names_ok(rest),hb,hok)}
        case Inr{(j,hj)}: Inr{(Index.NextIndex{j},hj)}

def decide_root_names(+xs: List<&2,Traversal.Located>) ->
    Either<{root_names_ok(xs) == True{} : Bool},
      (&i: Lists.At(Traversal.Located,xs) -> {root_entry_ok(Lists.get(Traversal.Located,xs,i)) == False{} : Bool})>:
  match xs:
    case []: Inl{{==}}
    case x <> rest: root_find_step(x,rest,root_entry_ok(x),{==},decide_root_names(rest))

def refute_root_origin(+entry: Traversal.Located, +orig: Syntax.Origin,
    +horig: {Syntax.origin(Traversal.declaration(entry)) == orig : Syntax.Origin},
    hbad: {root_entry_ok(entry) == False{} : Bool},
    at_root: {Syntax.origin(Traversal.declaration(entry)) == Syntax.SyntheticRoot{} : Syntax.Origin} ->
      {Name.text(Syntax.name(Traversal.declaration(entry))) == "Sing" : String}) -> Empty:
  match orig:
    case Syntax.SyntheticRoot{}:
      +hsing: {Name.text(Syntax.name(Traversal.declaration(entry))) == "Sing" : String} = at_root(horig)
      +hstr: {Lookup.str_eq(Name.text(Syntax.name(Traversal.declaration(entry))),"Sing") == True{} : Bool} =
        Lookup.str_eq_complete(Name.text(Syntax.name(Traversal.declaration(entry))),"Sing",hsing,
          Lookup.str_eq_refl(Name.text(Syntax.name(Traversal.declaration(entry)))))
      +hok: {root_entry_ok(entry) == True{} : Bool} =
        Equal.trans(Bool,root_entry_ok(entry),
          Lookup.str_eq(Name.text(Syntax.name(Traversal.declaration(entry))),"Sing"),True{},
          Equal.cong(Syntax.Origin,Bool,o => root_entry_origin_ok(entry,o),
            Syntax.origin(Traversal.declaration(entry)),Syntax.SyntheticRoot{},horig),hstr)
      Logic.false_true(Equal.trans(Bool,False{},root_entry_ok(entry),True{},
        Equal.sym(Bool,root_entry_ok(entry),False{},hbad),hok))
    case Syntax.Primitive{d}:
      Logic.false_true(Equal.trans(Bool,False{},root_entry_ok(entry),True{},
        Equal.sym(Bool,root_entry_ok(entry),False{},hbad),
        Equal.cong(Syntax.Origin,Bool,o => root_entry_origin_ok(entry,o),
          Syntax.origin(Traversal.declaration(entry)),Syntax.Primitive{d},horig)))
    case Syntax.User{}:
      Logic.false_true(Equal.trans(Bool,False{},root_entry_ok(entry),True{},
        Equal.sym(Bool,root_entry_ok(entry),False{},hbad),
        Equal.cong(Syntax.Origin,Bool,o => root_entry_origin_ok(entry,o),
          Syntax.origin(Traversal.declaration(entry)),Syntax.User{},horig)))

def certify_root_use(+ast: Traversal.AST,
    res: Either<{root_names_ok(Traversal.ast_entries(ast)) == True{} : Bool},
      (&i: Occurrence.At(ast) -> {root_entry_ok(Occurrence.entry(ast,i)) == False{} : Bool})>,
    rn: @+c: Occurrence.At(ast) ->
      {Syntax.origin(Occurrence.declaration(ast,c)) == Syntax.SyntheticRoot{} : Syntax.Origin} ->
      {Name.text(Syntax.name(Occurrence.declaration(ast,c))) == "Sing" : String}) ->
    {root_names_ok(Traversal.ast_entries(ast)) == True{} : Bool}:
  match res:
    case Inl{ok}: ok
    case Inr{(bad_i,hbad)}:
      +bad_i: Occurrence.At(ast) = bad_i
      +entry: Traversal.Located = Occurrence.entry(ast,bad_i)
      Index.absurd({root_names_ok(Traversal.ast_entries(ast)) == True{} : Bool},
        refute_root_origin(entry,Syntax.origin(Traversal.declaration(entry)),{==},hbad,
          horig => rn(bad_i,horig)))

def certify_root_names(+ast: Traversal.AST,
    rn: @+c: Occurrence.At(ast) ->
      {Syntax.origin(Occurrence.declaration(ast,c)) == Syntax.SyntheticRoot{} : Syntax.Origin} ->
      {Name.text(Syntax.name(Occurrence.declaration(ast,c))) == "Sing" : String}) ->
    {root_names_ok(Traversal.ast_entries(ast)) == True{} : Bool}:
  certify_root_use(ast,decide_root_names(Traversal.ast_entries(ast)),rn)

def root_entry_at(+xs: List<&2,Traversal.Located>, +hok: {root_names_ok(xs) == True{} : Bool},
    +i: Lists.At(Traversal.Located,xs)) -> {root_entry_ok(Lists.get(Traversal.Located,xs,i)) == True{} : Bool}:
  match xs:
    case []: Index.absurd({root_entry_ok(Lists.get(Traversal.Located,[],i)) == True{} : Bool},i)
    case x <> rest:
      match i:
        case Index.ZeroIndex{}: Lookup.and_left(root_entry_ok(x),root_names_ok(rest),hok)
        case Index.NextIndex{j}: root_entry_at(rest,Lookup.and_right(root_entry_ok(x),root_names_ok(rest),hok),j)

def root_name_at(+ast: Traversal.AST, +hok: {root_names_ok(Traversal.ast_entries(ast)) == True{} : Bool},
    +c: Occurrence.At(ast),
    horig: {Syntax.origin(Occurrence.declaration(ast,c)) == Syntax.SyntheticRoot{} : Syntax.Origin}) ->
    {Name.text(Syntax.name(Occurrence.declaration(ast,c))) == "Sing" : String}:
  +entry: Traversal.Located = Occurrence.entry(ast,c)
  +h_entry: {root_entry_ok(entry) == True{} : Bool} = root_entry_at(Traversal.ast_entries(ast),hok,c)
  +h_str: {Lookup.str_eq(Name.text(Syntax.name(Traversal.declaration(entry))),"Sing") == True{} : Bool} =
    Equal.trans(Bool,Lookup.str_eq(Name.text(Syntax.name(Traversal.declaration(entry))),"Sing"),
      root_entry_ok(entry),True{},
      Equal.cong(Syntax.Origin,Bool,o => root_entry_origin_ok(entry,o),
        Syntax.SyntheticRoot{},Syntax.origin(Traversal.declaration(entry)),
        Equal.sym(Syntax.Origin,Syntax.origin(Traversal.declaration(entry)),Syntax.SyntheticRoot{},horig)),
      h_entry)
  Lookup.str_eq_sound(Name.text(Syntax.name(Traversal.declaration(entry))),"Sing",h_str)

# Decidable certification of user_names.
def is_reserved_text(+s: String) -> Bool:
  Bool.or(Lookup.str_eq(s,"Sing"),
    Bool.or(Lookup.str_eq(s,"int"),
      Bool.or(Lookup.str_eq(s,"string"),Lookup.str_eq(s,"bool"))))

def reserved_of_bool_step3(+name: Name.Name, +b3: Bool,
    hb3: {Lookup.str_eq(Name.text(name),"string") == b3 : Bool},
    hor3: {Bool.or(b3,Lookup.str_eq(Name.text(name),"bool")) == True{} : Bool}) ->
    CompileInput.ReservedName(name):
  match b3:
    case True{}: (Registry.Primitive{Syntax.StringDomain{}},Lookup.str_eq_sound(Name.text(name),"string",hb3))
    case False{}: (Registry.Primitive{Syntax.BoolDomain{}},Lookup.str_eq_sound(Name.text(name),"bool",hor3))

def reserved_of_bool_step2(+name: Name.Name, +b2: Bool,
    hb2: {Lookup.str_eq(Name.text(name),"int") == b2 : Bool},
    hor2: {Bool.or(b2,Bool.or(Lookup.str_eq(Name.text(name),"string"),Lookup.str_eq(Name.text(name),"bool"))) == True{} : Bool}) ->
    CompileInput.ReservedName(name):
  match b2:
    case True{}: (Registry.Primitive{Syntax.IntDomain{}},Lookup.str_eq_sound(Name.text(name),"int",hb2))
    case False{}: reserved_of_bool_step3(name,Lookup.str_eq(Name.text(name),"string"),{==},hor2)

def reserved_of_bool_step1(+name: Name.Name, +b1: Bool,
    hb1: {Lookup.str_eq(Name.text(name),"Sing") == b1 : Bool},
    hor1: {Bool.or(b1,Bool.or(Lookup.str_eq(Name.text(name),"int"),Bool.or(Lookup.str_eq(Name.text(name),"string"),Lookup.str_eq(Name.text(name),"bool")))) == True{} : Bool}) ->
    CompileInput.ReservedName(name):
  match b1:
    case True{}: (Registry.Sing{},Lookup.str_eq_sound(Name.text(name),"Sing",hb1))
    case False{}: reserved_of_bool_step2(name,Lookup.str_eq(Name.text(name),"int"),{==},hor1)

def reserved_of_bool(+name: Name.Name, h: {is_reserved_text(Name.text(name)) == True{} : Bool}) ->
    CompileInput.ReservedName(name):
  reserved_of_bool_step1(name,Lookup.str_eq(Name.text(name),"Sing"),{==},h)

def or_left_true(-b: Bool) -> {Bool.or(True{},b) == True{} : Bool}:
  {==}

def or_intro_left(-a: Bool, -b: Bool, ha: {a == True{} : Bool}) -> {Bool.or(a,b) == True{} : Bool}:
  %Equal.sym(Bool,a,True{},ha) : {Bool.or(_,b) == True{} : Bool}
  {==}

def or_intro_right(+a: Bool, -b: Bool, hb: {b == True{} : Bool}) -> {Bool.or(a,b) == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: hb

def reserved_to_bool(+name: Name.Name, r: CompileInput.ReservedName(name)) ->
    {is_reserved_text(Name.text(name)) == True{} : Bool}:
  match r:
    case (id,hsame):
      match id:
        case Registry.Sing{}:
          or_intro_left(Lookup.str_eq(Name.text(name),"Sing"),
            Bool.or(Lookup.str_eq(Name.text(name),"int"),Bool.or(Lookup.str_eq(Name.text(name),"string"),Lookup.str_eq(Name.text(name),"bool"))),
            Lookup.str_eq_complete(Name.text(name),"Sing",hsame,Lookup.str_eq_refl(Name.text(name))))
        case Registry.Primitive{d}:
          match d:
            case Syntax.IntDomain{}:
              or_intro_right(Lookup.str_eq(Name.text(name),"Sing"),
                Bool.or(Lookup.str_eq(Name.text(name),"int"),Bool.or(Lookup.str_eq(Name.text(name),"string"),Lookup.str_eq(Name.text(name),"bool"))),
                or_intro_left(Lookup.str_eq(Name.text(name),"int"),
                  Bool.or(Lookup.str_eq(Name.text(name),"string"),Lookup.str_eq(Name.text(name),"bool")),
                  Lookup.str_eq_complete(Name.text(name),"int",hsame,Lookup.str_eq_refl(Name.text(name)))))
            case Syntax.StringDomain{}:
              or_intro_right(Lookup.str_eq(Name.text(name),"Sing"),
                Bool.or(Lookup.str_eq(Name.text(name),"int"),Bool.or(Lookup.str_eq(Name.text(name),"string"),Lookup.str_eq(Name.text(name),"bool"))),
                or_intro_right(Lookup.str_eq(Name.text(name),"int"),
                  Bool.or(Lookup.str_eq(Name.text(name),"string"),Lookup.str_eq(Name.text(name),"bool")),
                  or_intro_left(Lookup.str_eq(Name.text(name),"string"),Lookup.str_eq(Name.text(name),"bool"),
                    Lookup.str_eq_complete(Name.text(name),"string",hsame,Lookup.str_eq_refl(Name.text(name))))))
            case Syntax.BoolDomain{}:
              or_intro_right(Lookup.str_eq(Name.text(name),"Sing"),
                Bool.or(Lookup.str_eq(Name.text(name),"int"),Bool.or(Lookup.str_eq(Name.text(name),"string"),Lookup.str_eq(Name.text(name),"bool"))),
                or_intro_right(Lookup.str_eq(Name.text(name),"int"),
                  Bool.or(Lookup.str_eq(Name.text(name),"string"),Lookup.str_eq(Name.text(name),"bool")),
                  or_intro_right(Lookup.str_eq(Name.text(name),"string"),Lookup.str_eq(Name.text(name),"bool"),
                    Lookup.str_eq_complete(Name.text(name),"bool",hsame,Lookup.str_eq_refl(Name.text(name))))))

def user_entry_origin_ok(+entry: Traversal.Located, orig: Syntax.Origin) -> Bool:
  match orig:
    case Syntax.SyntheticRoot{}: True{}
    case Syntax.Primitive{d}: True{}
    case Syntax.User{}: Bool.not(is_reserved_text(Name.text(Syntax.name(Traversal.declaration(entry)))))

def user_entry_ok(+entry: Traversal.Located) -> Bool:
  user_entry_origin_ok(entry,Syntax.origin(Traversal.declaration(entry)))

def user_names_ok(+xs: List<&2,Traversal.Located>) -> Bool:
  match xs:
    case []: True{}
    case x <> rest: Bool.and(user_entry_ok(x),user_names_ok(rest))

def user_find_step(+x: Traversal.Located, +rest: List<&2,Traversal.Located>,
    +b: Bool, hb: {user_entry_ok(x) == b : Bool},
    rec: Either<{user_names_ok(rest) == True{} : Bool},
      (&j: Lists.At(Traversal.Located,rest) -> {user_entry_ok(Lists.get(Traversal.Located,rest,j)) == False{} : Bool})>) ->
    Either<{user_names_ok(x <> rest) == True{} : Bool},
      (&i: Lists.At(Traversal.Located,x <> rest) -> {user_entry_ok(Lists.get(Traversal.Located,x <> rest,i)) == False{} : Bool})>:
  match b:
    case False{}: Inr{(Index.ZeroIndex{},hb)}
    case True{}:
      match rec:
        case Inl{hok}: Inl{Lookup.and_join(user_entry_ok(x),user_names_ok(rest),hb,hok)}
        case Inr{(j,hj)}: Inr{(Index.NextIndex{j},hj)}

def decide_user_names(+xs: List<&2,Traversal.Located>) ->
    Either<{user_names_ok(xs) == True{} : Bool},
      (&i: Lists.At(Traversal.Located,xs) -> {user_entry_ok(Lists.get(Traversal.Located,xs,i)) == False{} : Bool})>:
  match xs:
    case []: Inl{{==}}
    case x <> rest: user_find_step(x,rest,user_entry_ok(x),{==},decide_user_names(rest))

def not_false_to_true(+b: Bool, h: {Bool.not(b) == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: Index.absurd({False{} == True{} : Bool},Logic.false_true(Equal.sym(Bool,True{},False{},h)))

def refute_user_origin(+entry: Traversal.Located, +orig: Syntax.Origin,
    +horig: {Syntax.origin(Traversal.declaration(entry)) == orig : Syntax.Origin},
    hbad: {user_entry_ok(entry) == False{} : Bool},
    at_user: {Syntax.origin(Traversal.declaration(entry)) == Syntax.User{} : Syntax.Origin} ->
      CompileInput.ReservedName(Syntax.name(Traversal.declaration(entry))) -> Empty) -> Empty:
  match orig:
    case Syntax.SyntheticRoot{}:
      Logic.false_true(Equal.trans(Bool,False{},user_entry_ok(entry),True{},
        Equal.sym(Bool,user_entry_ok(entry),False{},hbad),
        Equal.cong(Syntax.Origin,Bool,o => user_entry_origin_ok(entry,o),
          Syntax.origin(Traversal.declaration(entry)),Syntax.SyntheticRoot{},horig)))
    case Syntax.Primitive{d}:
      Logic.false_true(Equal.trans(Bool,False{},user_entry_ok(entry),True{},
        Equal.sym(Bool,user_entry_ok(entry),False{},hbad),
        Equal.cong(Syntax.Origin,Bool,o => user_entry_origin_ok(entry,o),
          Syntax.origin(Traversal.declaration(entry)),Syntax.Primitive{d},horig)))
    case Syntax.User{}:
      +hnot_res: {Bool.not(is_reserved_text(Name.text(Syntax.name(Traversal.declaration(entry))))) == False{} : Bool} =
        Equal.trans(Bool,Bool.not(is_reserved_text(Name.text(Syntax.name(Traversal.declaration(entry))))),
          user_entry_ok(entry),False{},
          Equal.cong(Syntax.Origin,Bool,o => user_entry_origin_ok(entry,o),
            Syntax.User{},Syntax.origin(Traversal.declaration(entry)),
            Equal.sym(Syntax.Origin,Syntax.origin(Traversal.declaration(entry)),Syntax.User{},horig)),
          hbad)
      +hres: {is_reserved_text(Name.text(Syntax.name(Traversal.declaration(entry)))) == True{} : Bool} =
        not_false_to_true(is_reserved_text(Name.text(Syntax.name(Traversal.declaration(entry)))),hnot_res)
      at_user(horig,reserved_of_bool(Syntax.name(Traversal.declaration(entry)),hres))

def certify_user_use(+ast: Traversal.AST,
    res: Either<{user_names_ok(Traversal.ast_entries(ast)) == True{} : Bool},
      (&i: Occurrence.At(ast) -> {user_entry_ok(Occurrence.entry(ast,i)) == False{} : Bool})>,
    un: @+c: Occurrence.At(ast) ->
      {Syntax.origin(Occurrence.declaration(ast,c)) == Syntax.User{} : Syntax.Origin} ->
      CompileInput.ReservedName(Syntax.name(Occurrence.declaration(ast,c))) -> Empty) ->
    {user_names_ok(Traversal.ast_entries(ast)) == True{} : Bool}:
  match res:
    case Inl{ok}: ok
    case Inr{(bad_i,hbad)}:
      +bad_i: Occurrence.At(ast) = bad_i
      +entry: Traversal.Located = Occurrence.entry(ast,bad_i)
      Index.absurd({user_names_ok(Traversal.ast_entries(ast)) == True{} : Bool},
        refute_user_origin(entry,Syntax.origin(Traversal.declaration(entry)),{==},hbad,
          horig => r => un(bad_i,horig,r)))

def certify_user_names(+ast: Traversal.AST,
    un: @+c: Occurrence.At(ast) ->
      {Syntax.origin(Occurrence.declaration(ast,c)) == Syntax.User{} : Syntax.Origin} ->
      CompileInput.ReservedName(Syntax.name(Occurrence.declaration(ast,c))) -> Empty) ->
    {user_names_ok(Traversal.ast_entries(ast)) == True{} : Bool}:
  certify_user_use(ast,decide_user_names(Traversal.ast_entries(ast)),un)

def user_entry_at(+xs: List<&2,Traversal.Located>, +hok: {user_names_ok(xs) == True{} : Bool},
    +i: Lists.At(Traversal.Located,xs)) -> {user_entry_ok(Lists.get(Traversal.Located,xs,i)) == True{} : Bool}:
  match xs:
    case []: Index.absurd({user_entry_ok(Lists.get(Traversal.Located,[],i)) == True{} : Bool},i)
    case x <> rest:
      match i:
        case Index.ZeroIndex{}: Lookup.and_left(user_entry_ok(x),user_names_ok(rest),hok)
        case Index.NextIndex{j}: user_entry_at(rest,Lookup.and_right(user_entry_ok(x),user_names_ok(rest),hok),j)

def user_name_not_reserved(+ast: Traversal.AST,
    +hok: {user_names_ok(Traversal.ast_entries(ast)) == True{} : Bool},
    +c: Occurrence.At(ast),
    horig: {Syntax.origin(Occurrence.declaration(ast,c)) == Syntax.User{} : Syntax.Origin},
    res: CompileInput.ReservedName(Syntax.name(Occurrence.declaration(ast,c)))) -> Empty:
  +entry: Traversal.Located = Occurrence.entry(ast,c)
  +h_entry: {user_entry_ok(entry) == True{} : Bool} = user_entry_at(Traversal.ast_entries(ast),hok,c)
  +hnot: {Bool.not(is_reserved_text(Name.text(Syntax.name(Traversal.declaration(entry))))) == True{} : Bool} =
    Equal.trans(Bool,Bool.not(is_reserved_text(Name.text(Syntax.name(Traversal.declaration(entry))))),
      user_entry_ok(entry),True{},
      Equal.cong(Syntax.Origin,Bool,o => user_entry_origin_ok(entry,o),
        Syntax.User{},Syntax.origin(Traversal.declaration(entry)),
        Equal.sym(Syntax.Origin,Syntax.origin(Traversal.declaration(entry)),Syntax.User{},horig)),
      h_entry)
  +htrue: {is_reserved_text(Name.text(Syntax.name(Traversal.declaration(entry)))) == True{} : Bool} =
    reserved_to_bool(Syntax.name(Traversal.declaration(entry)),res)
  Logic.false_true(Equal.trans(Bool,False{},
    Bool.not(is_reserved_text(Name.text(Syntax.name(Traversal.declaration(entry))))),True{},
    Equal.sym(Bool,Bool.not(is_reserved_text(Name.text(Syntax.name(Traversal.declaration(entry))))),False{},
      Equal.cong(Bool,Bool,Bool.not,is_reserved_text(Name.text(Syntax.name(Traversal.declaration(entry)))),True{},htrue)),
    hnot))

def true_false(eq: {True{} == False{} : Bool}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},eq))

# Table 8 canonical primitive domain names are distinct from each other and from "Sing".
def primitive_name_ne_sing(+d: Syntax.PrimitiveDomain,
    eq: {Name.text(Syntax.primitive_name(d)) == "Sing" : String}) -> Empty:
  match d:
    case Syntax.IntDomain{}:
      true_false(Equal.cong(String,Bool,s => Lookup.str_eq("int",s),"int","Sing",eq))
    case Syntax.StringDomain{}:
      true_false(Equal.cong(String,Bool,s => Lookup.str_eq("string",s),"string","Sing",eq))
    case Syntax.BoolDomain{}:
      true_false(Equal.cong(String,Bool,s => Lookup.str_eq("bool",s),"bool","Sing",eq))

def primitive_name_injective(+d: Syntax.PrimitiveDomain, +e: Syntax.PrimitiveDomain,
    eq: {Name.text(Syntax.primitive_name(d)) == Name.text(Syntax.primitive_name(e)) : String}) ->
    {d == e : Syntax.PrimitiveDomain}:
  match d:
    case Syntax.IntDomain{}:
      match e:
        case Syntax.IntDomain{}: {==}
        case Syntax.StringDomain{}:
          Index.absurd({Syntax.IntDomain{} == Syntax.StringDomain{} : Syntax.PrimitiveDomain},
            true_false(Equal.cong(String,Bool,s => Lookup.str_eq("int",s),"int","string",eq)))
        case Syntax.BoolDomain{}:
          Index.absurd({Syntax.IntDomain{} == Syntax.BoolDomain{} : Syntax.PrimitiveDomain},
            true_false(Equal.cong(String,Bool,s => Lookup.str_eq("int",s),"int","bool",eq)))
    case Syntax.StringDomain{}:
      match e:
        case Syntax.IntDomain{}:
          Index.absurd({Syntax.StringDomain{} == Syntax.IntDomain{} : Syntax.PrimitiveDomain},
            true_false(Equal.cong(String,Bool,s => Lookup.str_eq("string",s),"string","int",eq)))
        case Syntax.StringDomain{}: {==}
        case Syntax.BoolDomain{}:
          Index.absurd({Syntax.StringDomain{} == Syntax.BoolDomain{} : Syntax.PrimitiveDomain},
            true_false(Equal.cong(String,Bool,s => Lookup.str_eq("string",s),"string","bool",eq)))
    case Syntax.BoolDomain{}:
      match e:
        case Syntax.IntDomain{}:
          Index.absurd({Syntax.BoolDomain{} == Syntax.IntDomain{} : Syntax.PrimitiveDomain},
            true_false(Equal.cong(String,Bool,s => Lookup.str_eq("bool",s),"bool","int",eq)))
        case Syntax.StringDomain{}:
          Index.absurd({Syntax.BoolDomain{} == Syntax.StringDomain{} : Syntax.PrimitiveDomain},
            true_false(Equal.cong(String,Bool,s => Lookup.str_eq("bool",s),"bool","string",eq)))
        case Syntax.BoolDomain{}: {==}

def prim_name_from_clause(+ast: Traversal.AST, +c: Occurrence.At(ast), +d: Syntax.PrimitiveDomain,
    clause: CompileInput.PrimClauseAt(Traversal.ast_root(ast),Occurrence.entry(ast,c),d)) ->
    {Name.text(Syntax.name(Occurrence.declaration(ast,c))) == Name.text(Syntax.primitive_name(d)) : String}:
  match clause:
    case (hp,r1):
      match r1:
        case (hr,r2):
          match r2:
            case (hs,hn): hn

def sing_to_origin_cases(+ast: Traversal.AST,
    +hprim: {CompileInput.prim_shapes_ok(Traversal.ast_root(ast),Traversal.ast_entries(ast)) == True{} : Bool},
    +huser: {user_names_ok(Traversal.ast_entries(ast)) == True{} : Bool},
    +c: Occurrence.At(ast), +orig: Syntax.Origin,
    +horig: {Syntax.origin(Occurrence.declaration(ast,c)) == orig : Syntax.Origin},
    hn: {Name.text(Syntax.name(Occurrence.declaration(ast,c))) == "Sing" : String}) ->
    {Syntax.origin(Occurrence.declaration(ast,c)) == Syntax.SyntheticRoot{} : Syntax.Origin}:
  match orig:
    case Syntax.SyntheticRoot{}: horig
    case Syntax.Primitive{d}:
      +hpname: {Name.text(Syntax.name(Occurrence.declaration(ast,c))) == Name.text(Syntax.primitive_name(d)) : String} =
        prim_name_from_clause(ast,c,d,CompileInput.prim_clause_at(ast,hprim,c,d,horig))
      Index.absurd({Syntax.origin(Occurrence.declaration(ast,c)) == Syntax.SyntheticRoot{} : Syntax.Origin},
        primitive_name_ne_sing(d,Equal.trans(String,Name.text(Syntax.primitive_name(d)),
          Name.text(Syntax.name(Occurrence.declaration(ast,c))),"Sing",
          Equal.sym(String,Name.text(Syntax.name(Occurrence.declaration(ast,c))),Name.text(Syntax.primitive_name(d)),hpname),
          hn)))
    case Syntax.User{}:
      Index.absurd({Syntax.origin(Occurrence.declaration(ast,c)) == Syntax.SyntheticRoot{} : Syntax.Origin},
        user_name_not_reserved(ast,huser,c,horig,(Registry.Sing{},hn)))

def prim_to_origin_cases(+ast: Traversal.AST,
    +hprim: {CompileInput.prim_shapes_ok(Traversal.ast_root(ast),Traversal.ast_entries(ast)) == True{} : Bool},
    +hroot: {root_names_ok(Traversal.ast_entries(ast)) == True{} : Bool},
    +huser: {user_names_ok(Traversal.ast_entries(ast)) == True{} : Bool},
    +c: Occurrence.At(ast), +d: Syntax.PrimitiveDomain, +orig: Syntax.Origin,
    +horig: {Syntax.origin(Occurrence.declaration(ast,c)) == orig : Syntax.Origin},
    hn: {Name.text(Syntax.name(Occurrence.declaration(ast,c))) == Name.text(Syntax.primitive_name(d)) : String}) ->
    {Syntax.origin(Occurrence.declaration(ast,c)) == Syntax.Primitive{d} : Syntax.Origin}:
  match orig:
    case Syntax.SyntheticRoot{}:
      +hsing: {Name.text(Syntax.name(Occurrence.declaration(ast,c))) == "Sing" : String} =
        root_name_at(ast,hroot,c,horig)
      Index.absurd({Syntax.origin(Occurrence.declaration(ast,c)) == Syntax.Primitive{d} : Syntax.Origin},
        primitive_name_ne_sing(d,Equal.trans(String,Name.text(Syntax.primitive_name(d)),
          Name.text(Syntax.name(Occurrence.declaration(ast,c))),"Sing",
          Equal.sym(String,Name.text(Syntax.name(Occurrence.declaration(ast,c))),Name.text(Syntax.primitive_name(d)),hn),
          hsing)))
    case Syntax.Primitive{e}:
      +hename: {Name.text(Syntax.name(Occurrence.declaration(ast,c))) == Name.text(Syntax.primitive_name(e)) : String} =
        prim_name_from_clause(ast,c,e,CompileInput.prim_clause_at(ast,hprim,c,e,horig))
      +hed: {e == d : Syntax.PrimitiveDomain} =
        primitive_name_injective(e,d,Equal.trans(String,Name.text(Syntax.primitive_name(e)),
          Name.text(Syntax.name(Occurrence.declaration(ast,c))),Name.text(Syntax.primitive_name(d)),
          Equal.sym(String,Name.text(Syntax.name(Occurrence.declaration(ast,c))),Name.text(Syntax.primitive_name(e)),hename),
          hn))
      Equal.trans(Syntax.Origin,Syntax.origin(Occurrence.declaration(ast,c)),Syntax.Primitive{e},Syntax.Primitive{d},
        horig,Equal.cong(Syntax.PrimitiveDomain,Syntax.Origin,x => Syntax.Primitive{x},e,d,hed))
    case Syntax.User{}:
      Index.absurd({Syntax.origin(Occurrence.declaration(ast,c)) == Syntax.Primitive{d} : Syntax.Origin},
        user_name_not_reserved(ast,huser,c,horig,(Registry.Primitive{d},hn)))

# [proof->req~clafer-compile-contract~1]
# [proof->req~clafer-mcs-disciplines~1]
def naming_from_certs(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hprim: {CompileInput.prim_shapes_ok(Traversal.ast_root(ast),Traversal.ast_entries(ast)) == True{} : Bool},
    +hroot: {root_names_ok(Traversal.ast_entries(ast)) == True{} : Bool},
    +huser: {user_names_ok(Traversal.ast_entries(ast)) == True{} : Bool}) ->
    Naming.Naming<Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompileFamily.family_code(ast,root_fallback),
      CompileFamily.roles_code(ast,root_fallback),
      labels_code(ast,root_fallback)>:
  Naming.Naming{
    c => {==},
    c => ordinary_naming_at(ast,root_fallback,c),
    c => slot => {==},
    c => (
      horig => root_name_at(ast,hroot,c,horig),
      hn => sing_to_origin_cases(ast,hprim,huser,c,Syntax.origin(Occurrence.declaration(ast,c)),{==},hn)
    ),
    c => d => (
      horig => prim_name_from_clause(ast,c,d,CompileInput.prim_clause_at(ast,hprim,c,d,horig)),
      hn => prim_to_origin_cases(ast,hprim,hroot,huser,c,d,Syntax.origin(Occurrence.declaration(ast,c)),{==},hn)
    )
  }

# Complete structural bundle consumed from one Compile.Input<ast>, ready for Slice 4 (`compile`).
type CertifiedStructure<-ast: Traversal.AST, -root_fallback: Occurrence.At(ast)> is Type:
  CertifiedStructure{
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +hprim: {CompileInput.prim_shapes_ok(Traversal.ast_root(ast),Traversal.ast_entries(ast)) == True{} : Bool},
    +hroot_names: {root_names_ok(Traversal.ast_entries(ast)) == True{} : Bool},
    +huser_names: {user_names_ok(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    family_valid: FamWF.WellFormed<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    cojoining: Cojoining.Cojoining<Occurrence.At(ast),Occurrence.At(ast),
      CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback)>,
    naming_valid: Naming.Naming<Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompileFamily.family_code(ast,root_fallback),
      CompileFamily.roles_code(ast,root_fallback),
      labels_code(ast,root_fallback)>,
    constraints_resolved: @+i: Occurrence.At(ast) -> @+j: Occurrence.Constraints(ast,i) ->
      {Context.constraint_context(Occurrence.constraint(ast,i,j)) == Occurrence.id(ast,i) : Context.DeclId} &
      SyntaxResolution.Resolved(value => Occurrence.Known(ast,value),Occurrence.constraint(ast,i,j))
  }

def finish_certified_structure(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hroot: {root_names_ok(Traversal.ast_entries(ast)) == True{} : Bool},
    +huser: {user_names_ok(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    cf: CompileFamily.CertifiedFamily<ast,root_fallback>) ->
    CertifiedStructure<ast,root_fallback>:
  match cf:
    case CompileFamily.CertifiedFamily{hnodup,hprim,rw,hrw,wf,cr}:
      CertifiedStructure{
        hnodup,
        hprim,
        hroot,
        huser,
        attachments,
        wf,
        Canonical.cojoining(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)),
        naming_from_certs(ast,root_fallback,hprim,hroot,huser),
        cr
      }

# [proof->req~clafer-compile-contract~1]
# [proof->req~clafer-compile-structure~1]
def certify_structure(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    input: CompileInput.Input<ast>) -> CertifiedStructure<ast,root_fallback>:
  match input:
    case CompileInput.Input{ast_wf,rn,un,attachments}:
      finish_certified_structure(ast,root_fallback,
        certify_root_names(ast,rn),certify_user_names(ast,un),attachments,
        CompileFamily.certify_family(ast,root_fallback,ast_wf))

def extract_naming(-ast: Traversal.AST, -root_fallback: Occurrence.At(ast),
    cs: CertifiedStructure<ast,root_fallback>) ->
    Naming.Naming<Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompileFamily.family_code(ast,root_fallback),
      CompileFamily.roles_code(ast,root_fallback),
      labels_code(ast,root_fallback)>:
  match cs:
    case CertifiedStructure{hnodup,hprim,hr,hu,att,wf,coj,nam,cr}: nam

# [proof->req~clafer-compile-structure~1]
def naming(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    input: CompileInput.Input<ast>) ->
    Naming.Naming<Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompileFamily.family_code(ast,root_fallback),
      CompileFamily.roles_code(ast,root_fallback),
      labels_code(ast,root_fallback)>:
  extract_naming(ast,root_fallback,certify_structure(ast,root_fallback,input))

# Identity, freshness and sharing laws (§6.2.4).
# [proof->req~clafer-compile-structure~1]
def heads_injective(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +c: Occurrence.At(ast), +d: Occurrence.At(ast),
    same: Cojoining.SameVertices(Occurrence.At(ast),Occurrence.At(ast),
      CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback),
      c,Roles.head(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c),
      d,Roles.head(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),d))) ->
    {c == d : Occurrence.At(ast)}:
  same

def heads_surjective(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), +v: Occurrence.At(ast)) ->
    &c: Occurrence.At(ast) ->
      Fn.At(Occurrence.At(ast),Occurrence.At(ast),
        Roles.heads(Occurrence.At(ast),Occurrence.At(ast),
          CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback)),
        c,v):
  (v,{==})

# [proof->req~clafer-compile-structure~1]
def fresh_heads(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +c: Occurrence.At(ast), +d: Occurrence.At(ast),
    distinct: {c == d : Occurrence.At(ast)} -> Empty,
    same_head: Cojoining.SameVertices(Occurrence.At(ast),Occurrence.At(ast),
      CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback),
      c,Roles.head(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c),
      d,Roles.head(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),d))) -> Empty:
  distinct(heads_injective(ast,root_fallback,c,d,same_head))

# [proof->req~clafer-compile-structure~1]
def fresh_maps(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +c: Occurrence.At(ast), +d: Occurrence.At(ast),
    distinct: {c == d : Occurrence.At(ast)} -> Empty,
    +m: Family.Maps(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c),
    +n: Family.Maps(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),d),
    same_map: {FamOcc.Ordinary{c,m} == FamOcc.Ordinary{d,n} :
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>}) -> Empty:
  distinct(FamOcc.owner_unique(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),
    FamOcc.Ordinary{c,m},FamOcc.Ordinary{d,n},same_map))

# [proof->req~clafer-compile-structure~1]
def names_preserved(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), +c: Occurrence.At(ast)) ->
    Fn.At(Occurrence.At(ast),Name.Name,
      Expected.heads(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        CompileFamily.family_code(ast,root_fallback),
        CompileFamily.roles_code(ast,root_fallback),
        labels_code(ast,root_fallback)),
      c,Syntax.name(Occurrence.declaration(ast,c))):
  {==}

# [proof->req~clafer-compile-structure~1]
def referents_preserved(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), +c: Occurrence.At(ast)) ->
    Fn.At(Occurrence.At(ast),Context.DeclId,
      Fn.compose(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
        Roles.heads(Occurrence.At(ast),Occurrence.At(ast),
          CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback)),
        Labels.class_referents(Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Context.DeclId,FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          labels_code(ast,root_fallback))),
      c,Lookup.source_id(ast,c)):
  {==}

def same_vertices_join(-C: Data, -V: Data, -family: Family.Code<C>, +roles: Roles.Code<C,V,family>,
    +c: C, +sc: Family.Classes(C,family,c), +d: C, +sd: Family.Classes(C,family,d),
    +t: C, +st: Family.Classes(C,family,t),
    ec: Cojoining.SameVertices(C,V,family,roles,c,sc,t,st),
    ed: Cojoining.SameVertices(C,V,family,roles,d,sd,t,st)) ->
    Cojoining.SameVertices(C,V,family,roles,c,sc,d,sd):
  match roles:
    case Roles.Code{vertex}:
      Equal.trans(V,vertex(c,sc),vertex(t,st),vertex(d,sd),ec,Equal.sym(V,vertex(d,sd),vertex(t,st),ed))

# [proof->req~clafer-compile-structure~1]
def shared_target(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +c: Occurrence.At(ast), +d: Occurrence.At(ast), +t: Occurrence.At(ast),
    hc: {Syntax.target(Syntax.reference(Occurrence.declaration(ast,c))) == Some{Lookup.source_id(ast,t)} : Maybe<&2,Context.DeclId>},
    hd: {Syntax.target(Syntax.reference(Occurrence.declaration(ast,d))) == Some{Lookup.source_id(ast,t)} : Maybe<&2,Context.DeclId>},
    +sc: Family.Classes(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c),
    +sd: Family.Classes(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),d),
    rc: Cojoining.RoleAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c,sc,Local.TargetRole{}),
    rd: Cojoining.RoleAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),d,sd,Local.TargetRole{})) ->
    Cojoining.SameVertices(Occurrence.At(ast),Occurrence.At(ast),
      CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback),c,sc,d,sd):
  +htc: Family.TargetAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c,Some{t}) =
    CompileFamily.target_id_to_eq(ast,root_fallback,hnodup,c,t,hc)
  +htd: Family.TargetAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),d,Some{t}) =
    CompileFamily.target_id_to_eq(ast,root_fallback,hnodup,d,t,hd)
  same_vertices_join(Occurrence.At(ast),Occurrence.At(ast),
    CompileFamily.family_code(ast,root_fallback),
    CompileFamily.roles_code(ast,root_fallback),
    c,sc,d,sd,t,Roles.head(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),t),
    Canonical.target(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c,t,htc,sc,rc),
    Canonical.target(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),d,t,htd,sd,rd))
