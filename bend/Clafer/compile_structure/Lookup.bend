import Base
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Lists.bend as Lists
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../validity/Facts.bend as Facts
import ../validity/WellFormed.bend as WellFormed
import ../validity/Project.bend as Project
import ../mcs_family/Reference.bend as FamilyRef
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/semantic/Fixture.bend as Logic

# SoSyM §6.2.4: terminating finite preorder lookup without recursive reference traversal.

def and_left(+a: Bool, -b: Bool, proof: {Bool.and(a,b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case False{}: Index.absurd({False{} == True{} : Bool},Logic.false_true(proof))
    case True{}: {==}

def and_right(+a: Bool, -b: Bool, proof: {Bool.and(a,b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case False{}: Index.absurd({b == True{} : Bool},Logic.false_true(proof))
    case True{}: proof

def and_join(-a: Bool, -b: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) -> {Bool.and(a,b) == True{} : Bool}:
  %Equal.sym(Bool,a,True{},ha) : {Bool.and(_,b) == True{} : Bool}
  hb

def not_or_left(+a: Bool, -b: Bool, proof: {Bool.not(Bool.or(a,b)) == True{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}: {==}
    case True{}: Index.absurd({True{} == False{} : Bool},Logic.false_true(proof))

def not_or_right(+a: Bool, -b: Bool, proof: {Bool.not(Bool.or(a,b)) == True{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match a:
    case False{}: proof
    case True{}: Index.absurd({Bool.not(b) == True{} : Bool},Logic.false_true(proof))

def bool_eq(a: Bool, b: Bool) -> Bool:
  match a:
    case False{}:
      match b:
        case False{}: True{}
        case True{}: False{}
    case True{}:
      match b:
        case False{}: False{}
        case True{}: True{}

def bool_eq_refl(+a: Bool) -> {bool_eq(a,a) == True{} : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

def bool_eq_sound(+a: Bool, +b: Bool, h: {bool_eq(a,b) == True{} : Bool}) -> {a == b : Bool}:
  match a:
    case False{}:
      match b:
        case False{}: {==}
        case True{}: Index.absurd({False{} == True{} : Bool},Logic.false_true(h))
    case True{}:
      match b:
        case False{}: Index.absurd({True{} == False{} : Bool},Logic.false_true(h))
        case True{}: {==}

def word_eq(+n: Nat, a: Word(n), b: Word(n)) -> Bool:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}: True{}
    case 1n+p:
      match a b:
        case WCon{ha,ta} WCon{hb,tb}: Bool.and(bool_eq(ha,hb),word_eq(p,ta,tb))

def word_eq_refl(+n: Nat, +a: Word(n)) -> {word_eq(n,a,a) == True{} : Bool}:
  match n:
    case 0n:
      match a:
        case WNil{}: {==}
    case 1n+p:
      match a:
        case WCon{ha,ta}: and_join(bool_eq(ha,ha),word_eq(p,ta,ta),bool_eq_refl(ha),word_eq_refl(p,ta))

def word_con_congr(-p: Nat, +h1: Bool, +h2: Bool, +t1: Word(p), +t2: Word(p),
    eh: {h1 == h2 : Bool}, et: {t1 == t2 : Word(p)}) -> {WCon{h1,t1} == WCon{h2,t2} : Word.Con<p>}:
  Equal.trans(Word.Con<p>,WCon{h1,t1},WCon{h2,t1},WCon{h2,t2},
    Equal.cong(Bool,Word.Con<p>,x => WCon{x,t1},h1,h2,eh),
    Equal.cong(Word(p),Word.Con<p>,y => WCon{h2,y},t1,t2,et))

def word_eq_sound(+n: Nat, +a: Word(n), +b: Word(n), h: {word_eq(n,a,b) == True{} : Bool}) -> {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}: {==}
    case 1n+p:
      match a b:
        case WCon{ha,ta} WCon{hb,tb}:
          +h: {Bool.and(bool_eq(ha,hb),word_eq(p,ta,tb)) == True{} : Bool} = h
          word_con_congr(p,ha,hb,ta,tb,
            bool_eq_sound(ha,hb,and_left(bool_eq(ha,hb),word_eq(p,ta,tb),h)),
            word_eq_sound(p,ta,tb,and_right(bool_eq(ha,hb),word_eq(p,ta,tb),h)))

def char_eq(a: Char, b: Char) -> Bool:
  match a b:
    case Chr{U32{wa}} Chr{U32{wb}}: word_eq(32n,wa,wb)

def char_eq_refl(+c: Char) -> {char_eq(c,c) == True{} : Bool}:
  match c:
    case Chr{U32{w}}: word_eq_refl(32n,w)

def char_eq_sound(+a: Char, +b: Char, h: {char_eq(a,b) == True{} : Bool}) -> {a == b : Char}:
  match a b:
    case Chr{U32{wa}} Chr{U32{wb}}:
      Equal.cong(Word(32n),Char,w => Chr{U32{w}},wa,wb,word_eq_sound(32n,wa,wb,h))

def str_eq(a: String, b: String) -> Bool:
  match a:
    case SNil{}:
      match b:
        case SNil{}: True{}
        case SCon{cb,tb}: False{}
    case SCon{ca,ta}:
      match b:
        case SNil{}: False{}
        case SCon{cb,tb}: Bool.and(char_eq(ca,cb),str_eq(ta,tb))

def str_eq_refl(+s: String) -> {str_eq(s,s) == True{} : Bool}:
  match s:
    case SNil{}: {==}
    case SCon{c,t}: and_join(char_eq(c,c),str_eq(t,t),char_eq_refl(c),str_eq_refl(t))

def str_eq_complete(-a: String, -b: String, same: {a == b : String}, refl_a: {str_eq(a,a) == True{} : Bool}) -> {str_eq(a,b) == True{} : Bool}:
  %same : {str_eq(a,_) == True{} : Bool}
  refl_a

def scon_congr(+c1: Char, +c2: Char, +t1: String, +t2: String,
    ec: {c1 == c2 : Char}, et: {t1 == t2 : String}) -> {SCon{c1,t1} == SCon{c2,t2} : String}:
  Equal.trans(String,SCon{c1,t1},SCon{c2,t1},SCon{c2,t2},
    Equal.cong(Char,String,x => SCon{x,t1},c1,c2,ec),
    Equal.cong(String,String,y => SCon{c2,y},t1,t2,et))

def str_eq_sound(+a: String, +b: String, h: {str_eq(a,b) == True{} : Bool}) -> {a == b : String}:
  match a:
    case SNil{}:
      match b:
        case SNil{}: {==}
        case SCon{cb,tb}: Index.absurd({SNil{} == SCon{cb,tb} : String},Logic.false_true(h))
    case SCon{ca,ta}:
      match b:
        case SNil{}: Index.absurd({SCon{ca,ta} == SNil{} : String},Logic.false_true(h))
        case SCon{cb,tb}:
          +h: {Bool.and(char_eq(ca,cb),str_eq(ta,tb)) == True{} : Bool} = h
          scon_congr(ca,cb,ta,tb,
            char_eq_sound(ca,cb,and_left(char_eq(ca,cb),str_eq(ta,tb),h)),
            str_eq_sound(ta,tb,and_right(char_eq(ca,cb),str_eq(ta,tb),h)))

def id_eq(+a: Context.DeclId, +b: Context.DeclId) -> Bool:
  Nat.is_eq(Context.decl_value(a),Context.decl_value(b))

def id_eq_refl(+a: Context.DeclId) -> {id_eq(a,a) == True{} : Bool}:
  Facts.eq_refl(Context.decl_value(a))

def id_eq_sound(+a: Context.DeclId, +b: Context.DeclId, h: {id_eq(a,b) == True{} : Bool}) -> {a == b : Context.DeclId}:
  Facts.id_cong(a,b,Facts.eq_sound(Context.decl_value(a),Context.decl_value(b),h))

def id_eq_complete(+a: Context.DeclId, +b: Context.DeclId, same: {a == b : Context.DeclId}) -> {id_eq(a,b) == True{} : Bool}:
  Facts.eq_complete(Context.decl_value(a),Context.decl_value(b),
    Equal.cong(Context.DeclId,Nat,Context.decl_value,a,b,same),id_eq_refl(a))

def entry_id(entry: Traversal.Located) -> Context.DeclId:
  Syntax.id(Traversal.declaration(entry))

def some_inj(-A: Data, +a: A, +b: A, eq: {Some{a} == Some{b} : Maybe<&2,A>}) -> {a == b : A}:
  Equal.cong(Maybe<&2,A>,A,m => FamilyRef.get(A,m,a),Some{a},Some{b},eq)

def none_some_absurd(-A: Data, -R: Type, -a: A, eq: {None{} == Some{a} : Maybe<&2,A>}) -> R:
  Index.absurd(R,Logic.false_true(Equal.cong(Maybe<&2,A>,Bool,FamilyRef.present(A),None{},Some{a},eq)))

def some_none_absurd(-A: Data, -R: Type, -a: A, eq: {Some{a} == None{} : Maybe<&2,A>}) -> R:
  none_some_absurd(A,R,a,Equal.sym(Maybe<&2,A>,Some{a},None{},eq))

def any_id_eq(+id: Context.DeclId, xs: List<&2,Traversal.Located>) -> Bool:
  match xs:
    case []: False{}
    case y <> rest: Bool.or(id_eq(id,entry_id(y)),any_id_eq(id,rest))

def is_nodup_ids(+xs: List<&2,Traversal.Located>) -> Bool:
  match xs:
    case []: True{}
    case x <> rest: Bool.and(Bool.not(any_id_eq(entry_id(x),rest)),is_nodup_ids(rest))

def any_id_step(+id: Context.DeclId, +y: Traversal.Located, +rest: List<&2,Traversal.Located>,
    +b: Bool, hb: {id_eq(id,entry_id(y)) == b : Bool},
    hor: {Bool.or(b,any_id_eq(id,rest)) == True{} : Bool},
    cont: {any_id_eq(id,rest) == True{} : Bool} -> Lists.Member(Context.DeclId,id,Occurrence.ids(rest))) ->
    Lists.Member(Context.DeclId,id,Occurrence.ids(y <> rest)):
  match b:
    case True{}: Inl{id_eq_sound(id,entry_id(y),hb)}
    case False{}: Inr{cont(hor)}

def any_id_member(+id: Context.DeclId, +xs: List<&2,Traversal.Located>,
    h: {any_id_eq(id,xs) == True{} : Bool}) -> Lists.Member(Context.DeclId,id,Occurrence.ids(xs)):
  match xs:
    case []: Index.absurd(Lists.Member(Context.DeclId,id,[]),Logic.false_true(h))
    case y <> rest:
      any_id_step(id,y,rest,id_eq(id,entry_id(y)),{==},h,hr => any_id_member(id,rest,hr))

def certify_head_id(+id: Context.DeclId, +rest: List<&2,Traversal.Located>,
    +b: Bool, hb: {any_id_eq(id,rest) == b : Bool},
    not_mem: Lists.Member(Context.DeclId,id,Occurrence.ids(rest)) -> Empty) ->
    {Bool.not(any_id_eq(id,rest)) == True{} : Bool}:
  match b:
    case False{}: Equal.cong(Bool,Bool,Bool.not,any_id_eq(id,rest),False{},hb)
    case True{}: Index.absurd({Bool.not(any_id_eq(id,rest)) == True{} : Bool},not_mem(any_id_member(id,rest,hb)))

def certify_nodup_ids(+xs: List<&2,Traversal.Located>,
    unique: Lists.Nodup(Context.DeclId,Occurrence.ids(xs))) -> {is_nodup_ids(xs) == True{} : Bool}:
  match xs:
    case []: {==}
    case x <> rest:
      match unique:
        case (not_mem,tail_unique):
          and_join(Bool.not(any_id_eq(entry_id(x),rest)),is_nodup_ids(rest),
            certify_head_id(entry_id(x),rest,any_id_eq(entry_id(x),rest),{==},not_mem),
            certify_nodup_ids(rest,tail_unique))

def not_any_at(+id: Context.DeclId, +xs: List<&2,Traversal.Located>, +j: Lists.At(Traversal.Located,xs),
    hnot: {Bool.not(any_id_eq(id,xs)) == True{} : Bool}) ->
    {id_eq(id,entry_id(Lists.get(Traversal.Located,xs,j))) == False{} : Bool}:
  match xs:
    case []: Index.absurd({id_eq(id,entry_id(Lists.get(Traversal.Located,[],j))) == False{} : Bool},j)
    case y <> rest:
      match j:
        case Index.ZeroIndex{}: not_or_left(id_eq(id,entry_id(y)),any_id_eq(id,rest),hnot)
        case Index.NextIndex{k}: not_any_at(id,rest,k,not_or_right(id_eq(id,entry_id(y)),any_id_eq(id,rest),hnot))

def nodup_injective(+xs: List<&2,Traversal.Located>, +hnodup: {is_nodup_ids(xs) == True{} : Bool},
    +i: Lists.At(Traversal.Located,xs), +j: Lists.At(Traversal.Located,xs),
    same: {entry_id(Lists.get(Traversal.Located,xs,i)) == entry_id(Lists.get(Traversal.Located,xs,j)) : Context.DeclId}) ->
    {i == j : Lists.At(Traversal.Located,xs)}:
  match xs:
    case []: Index.absurd({i == j : Lists.At(Traversal.Located,[])},i)
    case x <> rest:
      match i:
        case Index.ZeroIndex{}:
          match j:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j2}:
              +hhead: {Bool.not(any_id_eq(entry_id(x),rest)) == True{} : Bool} =
                and_left(Bool.not(any_id_eq(entry_id(x),rest)),is_nodup_ids(rest),hnodup)
              Index.absurd({Index.ZeroIndex{} == Index.NextIndex{j2} : Lists.At(Traversal.Located,x <> rest)},
                Logic.false_true(Equal.trans(Bool,False{},
                  id_eq(entry_id(x),entry_id(Lists.get(Traversal.Located,rest,j2))),True{},
                  Equal.sym(Bool,id_eq(entry_id(x),entry_id(Lists.get(Traversal.Located,rest,j2))),False{},
                    not_any_at(entry_id(x),rest,j2,hhead)),
                  id_eq_complete(entry_id(x),entry_id(Lists.get(Traversal.Located,rest,j2)),same))))
        case Index.NextIndex{i2}:
          match j:
            case Index.ZeroIndex{}:
              +hhead: {Bool.not(any_id_eq(entry_id(x),rest)) == True{} : Bool} =
                and_left(Bool.not(any_id_eq(entry_id(x),rest)),is_nodup_ids(rest),hnodup)
              Index.absurd({Index.NextIndex{i2} == Index.ZeroIndex{} : Lists.At(Traversal.Located,x <> rest)},
                Logic.false_true(Equal.trans(Bool,False{},
                  id_eq(entry_id(x),entry_id(Lists.get(Traversal.Located,rest,i2))),True{},
                  Equal.sym(Bool,id_eq(entry_id(x),entry_id(Lists.get(Traversal.Located,rest,i2))),False{},
                    not_any_at(entry_id(x),rest,i2,hhead)),
                  id_eq_complete(entry_id(x),entry_id(Lists.get(Traversal.Located,rest,i2)),
                    Equal.sym(Context.DeclId,entry_id(Lists.get(Traversal.Located,rest,i2)),entry_id(x),same)))))
            case Index.NextIndex{j2}:
              +htail: {is_nodup_ids(rest) == True{} : Bool} =
                and_right(Bool.not(any_id_eq(entry_id(x),rest)),is_nodup_ids(rest),hnodup)
              Equal.cong(Lists.At(Traversal.Located,rest),Lists.At(Traversal.Located,x <> rest),
                k => Index.NextIndex{k},i2,j2,nodup_injective(rest,htail,i2,j2,same))

def shift_option(-n: Nat, o: Maybe<&2,Index.At(n)>) -> Maybe<&2,Index.At(1n+n)>:
  match o:
    case None{}: None{}
    case Some{i}: Some{Index.NextIndex{i}}

def find_branch(-n: Nat, flag: Bool, rest_res: Maybe<&2,Index.At(n)>) -> Maybe<&2,Index.At(1n+n)>:
  match flag:
    case True{}: Some{Index.ZeroIndex{}}
    case False{}: shift_option(n,rest_res)

# [impl->req~clafer-compile-structure~1]
# [impl->req~clafer-finite-traversal~1]
def find_option(+xs: List<&2,Traversal.Located>, +id: Context.DeclId) ->
    Maybe<&2,Lists.At(Traversal.Located,xs)>:
  match xs:
    case []: None{}
    case x <> rest:
      find_branch(List.length(&2,Traversal.Located,rest),id_eq(entry_id(x),id),find_option(rest,id))

def find_or(+xs: List<&2,Traversal.Located>, +id: Context.DeclId,
    fallback: Lists.At(Traversal.Located,xs)) -> Lists.At(Traversal.Located,xs):
  FamilyRef.get(Lists.At(Traversal.Located,xs),find_option(xs,id),fallback)

def is_zero_index(-n: Nat, i: Index.At(1n+n)) -> Bool:
  match i:
    case Index.ZeroIndex{}: True{}
    case Index.NextIndex{j}: False{}

def shift_some_tail(+x: Traversal.Located, +rest: List<&2,Traversal.Located>, +id: Context.DeclId,
    +o: Maybe<&2,Lists.At(Traversal.Located,rest)>, +i: Lists.At(Traversal.Located,x <> rest),
    ho: {find_option(rest,id) == o : Maybe<&2,Lists.At(Traversal.Located,rest)>},
    hshift: {shift_option(List.length(&2,Traversal.Located,rest),o) == Some{i} : Maybe<&2,Lists.At(Traversal.Located,x <> rest)>},
    cont: @+j: Lists.At(Traversal.Located,rest) -> {find_option(rest,id) == Some{j} : Maybe<&2,Lists.At(Traversal.Located,rest)>} ->
      {entry_id(Lists.get(Traversal.Located,rest,j)) == id : Context.DeclId}) ->
    {entry_id(Lists.get(Traversal.Located,x <> rest,i)) == id : Context.DeclId}:
  match o:
    case None{}:
      none_some_absurd(Lists.At(Traversal.Located,x <> rest),
        {entry_id(Lists.get(Traversal.Located,x <> rest,i)) == id : Context.DeclId},i,hshift)
    case Some{j}:
      +j: Lists.At(Traversal.Located,rest) = j
      +hij: {Index.NextIndex{j} == i : Lists.At(Traversal.Located,x <> rest)} =
        some_inj(Lists.At(Traversal.Located,x <> rest),Index.NextIndex{j},i,hshift)
      %hij : {entry_id(Lists.get(Traversal.Located,x <> rest,_)) == id : Context.DeclId}
      cont(j,ho)

def find_branch_some_id(+x: Traversal.Located, +rest: List<&2,Traversal.Located>, +id: Context.DeclId,
    +flag: Bool, +i: Lists.At(Traversal.Located,x <> rest),
    hflag: {id_eq(entry_id(x),id) == flag : Bool},
    found: {find_branch(List.length(&2,Traversal.Located,rest),flag,find_option(rest,id)) == Some{i} : Maybe<&2,Lists.At(Traversal.Located,x <> rest)>},
    cont: @+j: Lists.At(Traversal.Located,rest) -> {find_option(rest,id) == Some{j} : Maybe<&2,Lists.At(Traversal.Located,rest)>} ->
      {entry_id(Lists.get(Traversal.Located,rest,j)) == id : Context.DeclId}) ->
    {entry_id(Lists.get(Traversal.Located,x <> rest,i)) == id : Context.DeclId}:
  match flag:
    case True{}:
      +hzi: {Index.ZeroIndex{} == i : Lists.At(Traversal.Located,x <> rest)} =
        some_inj(Lists.At(Traversal.Located,x <> rest),Index.ZeroIndex{},i,found)
      %hzi : {entry_id(Lists.get(Traversal.Located,x <> rest,_)) == id : Context.DeclId}
      id_eq_sound(entry_id(x),id,hflag)
    case False{}:
      shift_some_tail(x,rest,id,find_option(rest,id),i,{==},found,cont)

# [proof->req~clafer-compile-structure~1]
def find_option_some_id(+xs: List<&2,Traversal.Located>, +id: Context.DeclId,
    +i: Lists.At(Traversal.Located,xs),
    found: {find_option(xs,id) == Some{i} : Maybe<&2,Lists.At(Traversal.Located,xs)>}) ->
    {entry_id(Lists.get(Traversal.Located,xs,i)) == id : Context.DeclId}:
  match xs:
    case []: Index.absurd({entry_id(Lists.get(Traversal.Located,[],i)) == id : Context.DeclId},i)
    case x <> rest:
      find_branch_some_id(x,rest,id,id_eq(entry_id(x),id),i,{==},found,
        j => hj => find_option_some_id(rest,id,j,hj))

def find_or_id_step(+xs: List<&2,Traversal.Located>, +id: Context.DeclId,
    +w: Lists.At(Traversal.Located,xs), +o: Maybe<&2,Lists.At(Traversal.Located,xs)>,
    ho: {find_option(xs,id) == o : Maybe<&2,Lists.At(Traversal.Located,xs)>},
    hw: {entry_id(Lists.get(Traversal.Located,xs,w)) == id : Context.DeclId}) ->
    {entry_id(Lists.get(Traversal.Located,xs,FamilyRef.get(Lists.At(Traversal.Located,xs),o,w))) == id : Context.DeclId}:
  match o:
    case None{}: hw
    case Some{j}: find_option_some_id(xs,id,j,ho)

def find_or_id(+xs: List<&2,Traversal.Located>, +id: Context.DeclId,
    +w: Lists.At(Traversal.Located,xs),
    hw: {entry_id(Lists.get(Traversal.Located,xs,w)) == id : Context.DeclId}) ->
    {entry_id(Lists.get(Traversal.Located,xs,find_or(xs,id,w))) == id : Context.DeclId}:
  find_or_id_step(xs,id,w,find_option(xs,id),{==},hw)

# [proof->req~clafer-compile-structure~1]
def find_option_at(+xs: List<&2,Traversal.Located>, +hnodup: {is_nodup_ids(xs) == True{} : Bool},
    +i: Lists.At(Traversal.Located,xs)) ->
    {find_option(xs,entry_id(Lists.get(Traversal.Located,xs,i))) == Some{i} : Maybe<&2,Lists.At(Traversal.Located,xs)>}:
  match xs:
    case []: Index.absurd({find_option([],entry_id(Lists.get(Traversal.Located,[],i))) == Some{i} : Maybe<&2,Lists.At(Traversal.Located,[])>},i)
    case x <> rest:
      match i:
        case Index.ZeroIndex{}:
          Equal.cong(Bool,Maybe<&2,Lists.At(Traversal.Located,x <> rest)>,
            b => find_branch(List.length(&2,Traversal.Located,rest),b,find_option(rest,entry_id(x))),
            id_eq(entry_id(x),entry_id(x)),True{},id_eq_refl(entry_id(x)))
        case Index.NextIndex{j}:
          +hhead: {Bool.not(any_id_eq(entry_id(x),rest)) == True{} : Bool} =
            and_left(Bool.not(any_id_eq(entry_id(x),rest)),is_nodup_ids(rest),hnodup)
          +htail: {is_nodup_ids(rest) == True{} : Bool} =
            and_right(Bool.not(any_id_eq(entry_id(x),rest)),is_nodup_ids(rest),hnodup)
          +target_id: Context.DeclId = entry_id(Lists.get(Traversal.Located,rest,j))
          +hne: {id_eq(entry_id(x),target_id) == False{} : Bool} = not_any_at(entry_id(x),rest,j,hhead)
          +hrec: {find_option(rest,target_id) == Some{j} : Maybe<&2,Lists.At(Traversal.Located,rest)>} =
            find_option_at(rest,htail,j)
          Equal.trans(Maybe<&2,Lists.At(Traversal.Located,x <> rest)>,
            find_branch(List.length(&2,Traversal.Located,rest),id_eq(entry_id(x),target_id),find_option(rest,target_id)),
            shift_option(List.length(&2,Traversal.Located,rest),find_option(rest,target_id)),
            Some{Index.NextIndex{j}},
            Equal.cong(Bool,Maybe<&2,Lists.At(Traversal.Located,x <> rest)>,
              b => find_branch(List.length(&2,Traversal.Located,rest),b,find_option(rest,target_id)),
              id_eq(entry_id(x),target_id),False{},hne),
            Equal.cong(Maybe<&2,Lists.At(Traversal.Located,rest)>,Maybe<&2,Lists.At(Traversal.Located,x <> rest)>,
              shift_option(List.length(&2,Traversal.Located,rest)),find_option(rest,target_id),Some{j},hrec))

def find_option_known(+xs: List<&2,Traversal.Located>, +hnodup: {is_nodup_ids(xs) == True{} : Bool},
    +id: Context.DeclId, +i: Lists.At(Traversal.Located,xs),
    hi: {entry_id(Lists.get(Traversal.Located,xs,i)) == id : Context.DeclId}) ->
    {find_option(xs,id) == Some{i} : Maybe<&2,Lists.At(Traversal.Located,xs)>}:
  %hi : {find_option(xs,_) == Some{i} : Maybe<&2,Lists.At(Traversal.Located,xs)>}
  find_option_at(xs,hnodup,i)

def find_or_known(+xs: List<&2,Traversal.Located>, +hnodup: {is_nodup_ids(xs) == True{} : Bool},
    +id: Context.DeclId, +fallback: Lists.At(Traversal.Located,xs),
    +i: Lists.At(Traversal.Located,xs),
    hi: {entry_id(Lists.get(Traversal.Located,xs,i)) == id : Context.DeclId}) ->
    {find_or(xs,id,fallback) == i : Lists.At(Traversal.Located,xs)}:
  Equal.cong(Maybe<&2,Lists.At(Traversal.Located,xs)>,Lists.At(Traversal.Located,xs),
    m => FamilyRef.get(Lists.At(Traversal.Located,xs),m,fallback),
    find_option(xs,id),Some{i},find_option_known(xs,hnodup,id,i,hi))

# [impl->req~clafer-compile-structure~1]
def resolve(+ast: Traversal.AST, +id: Context.DeclId, known: Occurrence.Known(ast,id)) -> Occurrence.At(ast):
  match known:
    case (witness,eq): find_or(Traversal.ast_entries(ast),id,witness)

# [proof->req~clafer-compile-structure~1]
def resolve_id(+ast: Traversal.AST, +id: Context.DeclId, known: Occurrence.Known(ast,id)) ->
    {Occurrence.id(ast,resolve(ast,id,known)) == id : Context.DeclId}:
  match known:
    case (witness,eq): find_or_id(Traversal.ast_entries(ast),id,witness,eq)

def source_id(+ast: Traversal.AST, c: Occurrence.At(ast)) -> Context.DeclId:
  Occurrence.id(ast,c)

# [proof->req~clafer-compile-structure~1]
def source_id_injective_cert(+ast: Traversal.AST,
    +hnodup: {is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +c: Occurrence.At(ast), +d: Occurrence.At(ast),
    same: {source_id(ast,c) == source_id(ast,d) : Context.DeclId}) ->
    {c == d : Occurrence.At(ast)}:
  nodup_injective(Traversal.ast_entries(ast),hnodup,c,d,same)

def source_id_injective(+ast: Traversal.AST, valid: WellFormed.WellFormed<ast>,
    +c: Occurrence.At(ast), +d: Occurrence.At(ast),
    same: {source_id(ast,c) == source_id(ast,d) : Context.DeclId}) ->
    {c == d : Occurrence.At(ast)}:
  source_id_injective_cert(ast,certify_nodup_ids(Traversal.ast_entries(ast),Project.unique_ids(ast,valid)),c,d,same)

def resolve_source_id_cert(+ast: Traversal.AST,
    +hnodup: {is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +c: Occurrence.At(ast), known: Occurrence.Known(ast,source_id(ast,c))) ->
    {resolve(ast,source_id(ast,c),known) == c : Occurrence.At(ast)}:
  match known:
    case (witness,eq):
      +witness: Occurrence.At(ast) = witness
      +eq: {source_id(ast,witness) == source_id(ast,c) : Context.DeclId} = eq
      source_id_injective_cert(ast,hnodup,resolve(ast,source_id(ast,c),(witness,eq)),c,
        resolve_id(ast,source_id(ast,c),(witness,eq)))

def entry_unique_indexed(+ast: Traversal.AST,
    +hnodup: {is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +d: Traversal.Located, +e: Traversal.Located,
    idx_d: &cd: Occurrence.At(ast) -> {Traversal.at(ast,cd) == d : Traversal.Located},
    idx_e: &ce: Occurrence.At(ast) -> {Traversal.at(ast,ce) == e : Traversal.Located},
    same_id: {entry_id(d) == entry_id(e) : Context.DeclId}) ->
    {d == e : Traversal.Located}:
  match idx_d:
    case (cd,hcd):
      match idx_e:
        case (ce,hce):
          +cd: Occurrence.At(ast) = cd
          +hcd: {Traversal.at(ast,cd) == d : Traversal.Located} = hcd
          +ce: Occurrence.At(ast) = ce
          +hce: {Traversal.at(ast,ce) == e : Traversal.Located} = hce
          +hid_cd: {source_id(ast,cd) == entry_id(d) : Context.DeclId} =
            Equal.cong(Traversal.Located,Context.DeclId,entry_id,Traversal.at(ast,cd),d,hcd)
          +hid_ce: {source_id(ast,ce) == entry_id(e) : Context.DeclId} =
            Equal.cong(Traversal.Located,Context.DeclId,entry_id,Traversal.at(ast,ce),e,hce)
          +h_idx: {cd == ce : Occurrence.At(ast)} =
            source_id_injective_cert(ast,hnodup,cd,ce,
              Equal.trans(Context.DeclId,source_id(ast,cd),entry_id(d),source_id(ast,ce),hid_cd,
                Equal.trans(Context.DeclId,entry_id(d),entry_id(e),source_id(ast,ce),same_id,
                  Equal.sym(Context.DeclId,source_id(ast,ce),entry_id(e),hid_ce))))
          Equal.trans(Traversal.Located,d,Traversal.at(ast,cd),e,
            Equal.sym(Traversal.Located,Traversal.at(ast,cd),d,hcd),
            Equal.trans(Traversal.Located,Traversal.at(ast,cd),Traversal.at(ast,ce),e,
              Equal.cong(Occurrence.At(ast),Traversal.Located,k => Traversal.at(ast,k),cd,ce,h_idx),hce))

def entry_unique_cert(+ast: Traversal.AST,
    +hnodup: {is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +d: Traversal.Located, +e: Traversal.Located,
    dm: Lists.Member(Traversal.Located,d,Traversal.ast_entries(ast)),
    em: Lists.Member(Traversal.Located,e,Traversal.ast_entries(ast)),
    same_id: {entry_id(d) == entry_id(e) : Context.DeclId}) ->
    {d == e : Traversal.Located}:
  entry_unique_indexed(ast,hnodup,d,e,Traversal.every_entry(ast,d,dm),Traversal.every_entry(ast,e,em),same_id)

# [impl->req~clafer-compile-structure~1]
def resolve_option(+ast: Traversal.AST, o: Maybe<&2,Context.DeclId>) -> Maybe<&2,Occurrence.At(ast)>:
  match o:
    case None{}: None{}
    case Some{id}: find_option(Traversal.ast_entries(ast),id)

# [proof->req~clafer-compile-structure~1]
def resolve_option_some_to_id(+ast: Traversal.AST, +o: Maybe<&2,Context.DeclId>, +c: Occurrence.At(ast),
    eq: {resolve_option(ast,o) == Some{c} : Maybe<&2,Occurrence.At(ast)>}) ->
    {o == Some{source_id(ast,c)} : Maybe<&2,Context.DeclId>}:
  match o:
    case None{}:
      none_some_absurd(Occurrence.At(ast),{None{} == Some{source_id(ast,c)} : Maybe<&2,Context.DeclId>},c,eq)
    case Some{id}:
      Equal.cong(Context.DeclId,Maybe<&2,Context.DeclId>,x => Some{x},id,source_id(ast,c),
        Equal.sym(Context.DeclId,source_id(ast,c),id,
          find_option_some_id(Traversal.ast_entries(ast),id,c,eq)))

# [proof->req~clafer-compile-structure~1]
def resolve_option_id_to_some(+ast: Traversal.AST,
    +hnodup: {is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +o: Maybe<&2,Context.DeclId>, +c: Occurrence.At(ast),
    eq: {o == Some{source_id(ast,c)} : Maybe<&2,Context.DeclId>}) ->
    {resolve_option(ast,o) == Some{c} : Maybe<&2,Occurrence.At(ast)>}:
  %Equal.sym(Maybe<&2,Context.DeclId>,o,Some{source_id(ast,c)},eq) :
    {resolve_option(ast,_) == Some{c} : Maybe<&2,Occurrence.At(ast)>}
  find_option_at(Traversal.ast_entries(ast),hnodup,c)

def resolve_option_of_none(+ast: Traversal.AST, +o: Maybe<&2,Context.DeclId>,
    eq: {o == None{} : Maybe<&2,Context.DeclId>}) ->
    {resolve_option(ast,o) == None{} : Maybe<&2,Occurrence.At(ast)>}:
  Equal.cong(Maybe<&2,Context.DeclId>,Maybe<&2,Occurrence.At(ast)>,m => resolve_option(ast,m),o,None{},eq)

def resolve_option_to_none_known(+ast: Traversal.AST,
    +hnodup: {is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +id: Context.DeclId, known: Occurrence.Known(ast,id),
    eq: {find_option(Traversal.ast_entries(ast),id) == None{} : Maybe<&2,Occurrence.At(ast)>}) ->
    {Some{id} == None{} : Maybe<&2,Context.DeclId>}:
  match known:
    case (w,hw):
      some_none_absurd(Occurrence.At(ast),{Some{id} == None{} : Maybe<&2,Context.DeclId>},w,
        Equal.trans(Maybe<&2,Occurrence.At(ast)>,Some{w},find_option(Traversal.ast_entries(ast),id),None{},
          Equal.sym(Maybe<&2,Occurrence.At(ast)>,find_option(Traversal.ast_entries(ast),id),Some{w},
            find_option_known(Traversal.ast_entries(ast),hnodup,id,w,hw)),eq))

def resolve_option_to_none(+ast: Traversal.AST,
    +hnodup: {is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +o: Maybe<&2,Context.DeclId>,
    known_if_some: @+id: Context.DeclId -> {o == Some{id} : Maybe<&2,Context.DeclId>} -> Occurrence.Known(ast,id),
    eq: {resolve_option(ast,o) == None{} : Maybe<&2,Occurrence.At(ast)>}) ->
    {o == None{} : Maybe<&2,Context.DeclId>}:
  match o:
    case None{}: {==}
    case Some{id}: resolve_option_to_none_known(ast,hnodup,id,known_if_some(id,{==}),eq)

def resolve_option_ids_known(+ast: Traversal.AST,
    +hnodup: {is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +id: Context.DeclId, known: Occurrence.Known(ast,id)) ->
    {Occurrence.option_id(ast,find_option(Traversal.ast_entries(ast),id)) == Some{id} : Maybe<&2,Context.DeclId>}:
  match known:
    case (w,hw):
      +w: Occurrence.At(ast) = w
      +hw: {source_id(ast,w) == id : Context.DeclId} = hw
      Equal.trans(Maybe<&2,Context.DeclId>,
        Occurrence.option_id(ast,find_option(Traversal.ast_entries(ast),id)),
        Occurrence.option_id(ast,Some{w}),Some{id},
        Equal.cong(Maybe<&2,Occurrence.At(ast)>,Maybe<&2,Context.DeclId>,
          m => Occurrence.option_id(ast,m),find_option(Traversal.ast_entries(ast),id),Some{w},
          find_option_known(Traversal.ast_entries(ast),hnodup,id,w,hw)),
        Equal.cong(Context.DeclId,Maybe<&2,Context.DeclId>,x => Some{x},source_id(ast,w),id,hw))

def resolve_option_ids(+ast: Traversal.AST,
    +hnodup: {is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +o: Maybe<&2,Context.DeclId>,
    known_if_some: @+id: Context.DeclId -> {o == Some{id} : Maybe<&2,Context.DeclId>} -> Occurrence.Known(ast,id)) ->
    {Occurrence.option_id(ast,resolve_option(ast,o)) == o : Maybe<&2,Context.DeclId>}:
  match o:
    case None{}: {==}
    case Some{id}: resolve_option_ids_known(ast,hnodup,id,known_if_some(id,{==}))

# [impl->req~clafer-compile-structure~1]
def reference(+ast: Traversal.AST, +fallback: Occurrence.At(ast), r: Syntax.Reference) ->
    FamilyRef.Reference<Occurrence.At(ast)>:
  match r:
    case Syntax.BasicReference{}: FamilyRef.Basic{}
    case Syntax.SetReference{id}: FamilyRef.Set{find_or(Traversal.ast_entries(ast),id,fallback)}
    case Syntax.BagReference{id}: FamilyRef.Bag{find_or(Traversal.ast_entries(ast),id,fallback)}

# [proof->req~clafer-compile-structure~1]
def reference_kind(+ast: Traversal.AST, +fallback: Occurrence.At(ast), +r: Syntax.Reference) ->
    {FamilyRef.kind(Occurrence.At(ast),reference(ast,fallback,r)) == Syntax.kind(r) : Syntax.DeclKind}:
  match r:
    case Syntax.BasicReference{}: {==}
    case Syntax.SetReference{id}: {==}
    case Syntax.BagReference{id}: {==}

def is_basic_fam_ref(-C: Data, r: FamilyRef.Reference<C>) -> Bool:
  match r:
    case FamilyRef.Basic{}: True{}
    case FamilyRef.Set{t}: False{}
    case FamilyRef.Bag{t}: False{}

def reference_of_basic(+ast: Traversal.AST, +fallback: Occurrence.At(ast), +r: Syntax.Reference,
    eq: {r == Syntax.BasicReference{} : Syntax.Reference}) ->
    {reference(ast,fallback,r) == FamilyRef.Basic{} : FamilyRef.Reference<Occurrence.At(ast)>}:
  Equal.cong(Syntax.Reference,FamilyRef.Reference<Occurrence.At(ast)>,
    x => reference(ast,fallback,x),r,Syntax.BasicReference{},eq)

def reference_to_basic(+ast: Traversal.AST, +fallback: Occurrence.At(ast), +r: Syntax.Reference,
    eq: {reference(ast,fallback,r) == FamilyRef.Basic{} : FamilyRef.Reference<Occurrence.At(ast)>}) ->
    {r == Syntax.BasicReference{} : Syntax.Reference}:
  match r:
    case Syntax.BasicReference{}: {==}
    case Syntax.SetReference{id}:
      Index.absurd({Syntax.SetReference{id} == Syntax.BasicReference{} : Syntax.Reference},
        Logic.false_true(Equal.cong(FamilyRef.Reference<Occurrence.At(ast)>,Bool,
          is_basic_fam_ref(Occurrence.At(ast)),reference(ast,fallback,Syntax.SetReference{id}),FamilyRef.Basic{},eq)))
    case Syntax.BagReference{id}:
      Index.absurd({Syntax.BagReference{id} == Syntax.BasicReference{} : Syntax.Reference},
        Logic.false_true(Equal.cong(FamilyRef.Reference<Occurrence.At(ast)>,Bool,
          is_basic_fam_ref(Occurrence.At(ast)),reference(ast,fallback,Syntax.BagReference{id}),FamilyRef.Basic{},eq)))

def find_some_branch(+x: Traversal.Located, +rest: List<&2,Traversal.Located>, +id: Context.DeclId,
    +flag: Bool, hflag: {id_eq(entry_id(x),id) == flag : Bool},
    rec: &k: Lists.At(Traversal.Located,rest) -> {find_option(rest,id) == Some{k} : Maybe<&2,Lists.At(Traversal.Located,rest)>}) ->
    &k: Lists.At(Traversal.Located,x <> rest) ->
      {find_branch(List.length(&2,Traversal.Located,rest),flag,find_option(rest,id)) == Some{k} : Maybe<&2,Lists.At(Traversal.Located,x <> rest)>}:
  match flag:
    case True{}: (Index.ZeroIndex{},{==})
    case False{}:
      match rec:
        case (k,hk):
          (Index.NextIndex{k},Equal.cong(Maybe<&2,Lists.At(Traversal.Located,rest)>,
            Maybe<&2,Lists.At(Traversal.Located,x <> rest)>,
            shift_option(List.length(&2,Traversal.Located,rest)),find_option(rest,id),Some{k},hk))

def find_option_exists(+xs: List<&2,Traversal.Located>, +id: Context.DeclId,
    +w: Lists.At(Traversal.Located,xs),
    hw: {entry_id(Lists.get(Traversal.Located,xs,w)) == id : Context.DeclId}) ->
    &k: Lists.At(Traversal.Located,xs) -> {find_option(xs,id) == Some{k} : Maybe<&2,Lists.At(Traversal.Located,xs)>}:
  match xs:
    case []: Index.absurd((&k: Lists.At(Traversal.Located,[]) -> {find_option([],id) == Some{k} : Maybe<&2,Lists.At(Traversal.Located,[])>}),w)
    case x <> rest:
      match w:
        case Index.ZeroIndex{}:
          (Index.ZeroIndex{},Equal.cong(Bool,Maybe<&2,Lists.At(Traversal.Located,x <> rest)>,
            b => find_branch(List.length(&2,Traversal.Located,rest),b,find_option(rest,id)),
            id_eq(entry_id(x),id),True{},id_eq_complete(entry_id(x),id,hw)))
        case Index.NextIndex{w2}:
          find_some_branch(x,rest,id,id_eq(entry_id(x),id),{==},find_option_exists(rest,id,w2,hw))

def find_or_known_id_use(+xs: List<&2,Traversal.Located>, +id: Context.DeclId,
    +fallback: Lists.At(Traversal.Located,xs),
    ex: &k: Lists.At(Traversal.Located,xs) -> {find_option(xs,id) == Some{k} : Maybe<&2,Lists.At(Traversal.Located,xs)>}) ->
    {entry_id(Lists.get(Traversal.Located,xs,find_or(xs,id,fallback))) == id : Context.DeclId}:
  match ex:
    case (k,hk):
      +k: Lists.At(Traversal.Located,xs) = k
      +hk: {find_option(xs,id) == Some{k} : Maybe<&2,Lists.At(Traversal.Located,xs)>} = hk
      +hfor: {find_or(xs,id,fallback) == k : Lists.At(Traversal.Located,xs)} =
        Equal.cong(Maybe<&2,Lists.At(Traversal.Located,xs)>,Lists.At(Traversal.Located,xs),
          m => FamilyRef.get(Lists.At(Traversal.Located,xs),m,fallback),find_option(xs,id),Some{k},hk)
      Equal.trans(Context.DeclId,
        entry_id(Lists.get(Traversal.Located,xs,find_or(xs,id,fallback))),
        entry_id(Lists.get(Traversal.Located,xs,k)),id,
        Equal.cong(Lists.At(Traversal.Located,xs),Context.DeclId,
          idx => entry_id(Lists.get(Traversal.Located,xs,idx)),find_or(xs,id,fallback),k,hfor),
        find_option_some_id(xs,id,k,hk))

def find_or_known_id(+xs: List<&2,Traversal.Located>, +id: Context.DeclId,
    +fallback: Lists.At(Traversal.Located,xs), +w: Lists.At(Traversal.Located,xs),
    hw: {entry_id(Lists.get(Traversal.Located,xs,w)) == id : Context.DeclId}) ->
    {entry_id(Lists.get(Traversal.Located,xs,find_or(xs,id,fallback))) == id : Context.DeclId}:
  find_or_known_id_use(xs,id,fallback,find_option_exists(xs,id,w,hw))

def reference_target_ids_known(+ast: Traversal.AST, +fallback: Occurrence.At(ast),
    +id: Context.DeclId, known: Occurrence.Known(ast,id)) ->
    {Some{source_id(ast,find_or(Traversal.ast_entries(ast),id,fallback))} == Some{id} : Maybe<&2,Context.DeclId>}:
  match known:
    case (w,hw):
      Equal.cong(Context.DeclId,Maybe<&2,Context.DeclId>,x => Some{x},
        source_id(ast,find_or(Traversal.ast_entries(ast),id,fallback)),id,
        find_or_known_id(Traversal.ast_entries(ast),id,fallback,w,hw))

def reference_target_ids(+ast: Traversal.AST, +fallback: Occurrence.At(ast), +r: Syntax.Reference,
    target_known: @+id: Context.DeclId -> {Syntax.target(r) == Some{id} : Maybe<&2,Context.DeclId>} -> Occurrence.Known(ast,id)) ->
    {Occurrence.option_id(ast,FamilyRef.target(Occurrence.At(ast),reference(ast,fallback,r))) == Syntax.target(r) : Maybe<&2,Context.DeclId>}:
  match r:
    case Syntax.BasicReference{}: {==}
    case Syntax.SetReference{id}: reference_target_ids_known(ast,fallback,id,target_known(id,{==}))
    case Syntax.BagReference{id}: reference_target_ids_known(ast,fallback,id,target_known(id,{==}))

def reference_target_some_to_id(+ast: Traversal.AST, +fallback: Occurrence.At(ast),
    +r: Syntax.Reference, +t: Occurrence.At(ast),
    target_known: @+id: Context.DeclId -> {Syntax.target(r) == Some{id} : Maybe<&2,Context.DeclId>} -> Occurrence.Known(ast,id),
    eq: {FamilyRef.target(Occurrence.At(ast),reference(ast,fallback,r)) == Some{t} : Maybe<&2,Occurrence.At(ast)>}) ->
    {Syntax.target(r) == Some{source_id(ast,t)} : Maybe<&2,Context.DeclId>}:
  Equal.trans(Maybe<&2,Context.DeclId>,Syntax.target(r),
    Occurrence.option_id(ast,FamilyRef.target(Occurrence.At(ast),reference(ast,fallback,r))),
    Some{source_id(ast,t)},
    Equal.sym(Maybe<&2,Context.DeclId>,
      Occurrence.option_id(ast,FamilyRef.target(Occurrence.At(ast),reference(ast,fallback,r))),
      Syntax.target(r),reference_target_ids(ast,fallback,r,target_known)),
    Equal.cong(Maybe<&2,Occurrence.At(ast)>,Maybe<&2,Context.DeclId>,
      m => Occurrence.option_id(ast,m),
      FamilyRef.target(Occurrence.At(ast),reference(ast,fallback,r)),Some{t},eq))

def reference_target_id_to_some(+ast: Traversal.AST,
    +hnodup: {is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +fallback: Occurrence.At(ast), +r: Syntax.Reference, +t: Occurrence.At(ast),
    eq: {Syntax.target(r) == Some{source_id(ast,t)} : Maybe<&2,Context.DeclId>}) ->
    {FamilyRef.target(Occurrence.At(ast),reference(ast,fallback,r)) == Some{t} : Maybe<&2,Occurrence.At(ast)>}:
  match r:
    case Syntax.BasicReference{}:
      none_some_absurd(Context.DeclId,
        {None{} == Some{t} : Maybe<&2,Occurrence.At(ast)>},source_id(ast,t),eq)
    case Syntax.SetReference{id}:
      +hid: {id == source_id(ast,t) : Context.DeclId} =
        some_inj(Context.DeclId,id,source_id(ast,t),eq)
      Equal.cong(Occurrence.At(ast),Maybe<&2,Occurrence.At(ast)>,x => Some{x},
        find_or(Traversal.ast_entries(ast),id,fallback),t,
        find_or_known(Traversal.ast_entries(ast),hnodup,id,fallback,t,
          Equal.sym(Context.DeclId,id,source_id(ast,t),hid)))
    case Syntax.BagReference{id}:
      +hid: {id == source_id(ast,t) : Context.DeclId} =
        some_inj(Context.DeclId,id,source_id(ast,t),eq)
      Equal.cong(Occurrence.At(ast),Maybe<&2,Occurrence.At(ast)>,x => Some{x},
        find_or(Traversal.ast_entries(ast),id,fallback),t,
        find_or_known(Traversal.ast_entries(ast),hnodup,id,fallback,t,
          Equal.sym(Context.DeclId,id,source_id(ast,t),hid)))
