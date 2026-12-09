import Base
import ./BooleanPaths.bend as Boolean
import ../structure/Name.bend as Name

def equal_value(+text: String, +p: {Name.valid(text) == True{} : Bool}, +q: {Name.valid(text) == True{} : Bool}) ->
    {Name.Name{text,p} == Name.Name{text,q} : Name.Name}:
  Equal.cong({Name.valid(text) == True{} : Bool},Name.Name,proof => Name.Name{text,proof},p,q,
    Boolean.true_unique(Name.valid(text),p,q))

def equal_at(+text: String, +p: {Name.valid(text) == True{} : Bool}, -other: String, same: {text == other : String}) ->
    @+q: {Name.valid(other) == True{} : Bool} -> {Name.Name{text,p} == Name.Name{other,q} : Name.Name}:
  %same : @+q: {Name.valid(_) == True{} : Bool} -> {Name.Name{text,p} == Name.Name{_,q} : Name.Name}
  q => equal_value(text,p,q)

# Unicode admission evidence never creates a second string object.
# [proof->req~formalcd-naming~1]
def same_to_equal(+a: Name.Name, +b: Name.Name, same: Name.Same(a,b)) -> {a == b : Name.Name}:
  match a b:
    case Name.Name{text,p} Name.Name{other,q}:
      equal_at(text,p,other,same)(q)
