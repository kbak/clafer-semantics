import Base
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/semantic/Fixture.bend as Logic

# Unicode-scalar validity is preserved by the local target-map name suffix.
# Name equality remains equality of text, independent of its certificate.
def and_left(+a: Bool,-b: Bool,proof: {Bool.and(a,b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case False{}: Index.absurd({False{} == True{} : Bool},Logic.false_true(proof))
    case True{}: {==}

def and_right(+a: Bool,-b: Bool,proof: {Bool.and(a,b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case False{}: Index.absurd({b == True{} : Bool},Logic.false_true(proof))
    case True{}: proof

def and_join(-a: Bool,-b: Bool,first: {a == True{} : Bool},second: {b == True{} : Bool}) -> {Bool.and(a,b) == True{} : Bool}:
  %Equal.sym(Bool,a,True{},first) : {Bool.and(_,b) == True{} : Bool}
  second

# [proof->req~formalcd-naming~1]
def valid_append(+first: String,+second: String,+first_valid: {Name.valid(first) == True{} : Bool},second_valid: {Name.valid(second) == True{} : Bool}) -> {Name.valid(String.append(first,second)) == True{} : Bool}:
  match first:
    case SNil{}: second_valid
    case SCon{Chr{n},rest}:
      and_join(Name.scalar(n),Name.valid(String.append(rest,second)),
        and_left(Name.scalar(n),Name.valid(rest),first_valid),
        valid_append(rest,second,and_right(Name.scalar(n),Name.valid(rest),first_valid),second_valid))

# [impl->req~formalcd-naming~1]
def append(+first: Name.Name,+second: Name.Name) -> Name.Name:
  match first second:
    case Name.Name{a,ha} Name.Name{b,hb}:
      Name.Name{String.append(a,b),valid_append(a,b,ha,hb)}

# [proof->req~formalcd-naming~1]
def append_text(+first: Name.Name,+second: Name.Name) -> {Name.text(append(first,second)) == String.append(Name.text(first),Name.text(second)) : String}:
  match first second:
    case Name.Name{a,ha} Name.Name{b,hb}: {==}

# SoSyM Figure16/Table4: the target map is named by the clafer plus '*'.
# [impl->req~clafer-individual-shapes~1]
def target(+name: Name.Name) -> Name.Name:
  append(name,Name.Name{"*",{==}})

# [proof->req~clafer-individual-shapes~1]
def target_text(+name: Name.Name) -> {Name.text(target(name)) == String.append(Name.text(name),"*") : String}:
  append_text(name,Name.Name{"*",{==}})

# [proof->req~clafer-individual-shapes~1]
def target_empty() -> Name.Same(target(Name.Name{"",{==}}),Name.Name{"*",{==}}):
  {==}

# [proof->req~clafer-individual-shapes~1]
def target_unicode() -> Name.Same(target(Name.Name{"相机📷",{==}}),Name.Name{"相机📷*",{==}}):
  {==}

# [proof->req~formalcd-naming~1]
def append_same(+first: Name.Name,+first2: Name.Name,+second: Name.Name,+second2: Name.Name,
    left: Name.Same(first,first2),right: Name.Same(second,second2)) -> Name.Same(append(first,second),append(first2,second2)):
  match first first2 second second2:
    case Name.Name{a,ha} Name.Name{a2,ha2} Name.Name{b,hb} Name.Name{b2,hb2}:
      Equal.trans(String,String.append(a,b),String.append(a2,b),String.append(a2,b2),
        Equal.cong(String,String,x => String.append(x,b),a,a2,left),
        Equal.cong(String,String,x => String.append(a2,x),b,b2,right))
