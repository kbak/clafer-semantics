import Base

# Equality of booleans is discrete. Encode/decode proves uniqueness of its
# equality certificates constructively; this is not proof irrelevance for
# arbitrary types or a function-extensionality axiom.
def Code(x: Bool, y: Bool) -> Data:
  match x y:
    case False{} False{}: Unit
    case True{} True{}: Unit
    case False{} True{}: Empty
    case True{} False{}: Empty

def reflexive(+x: Bool) -> Code(x,x):
  match x:
    case False{}: Unit{}
    case True{}: Unit{}

def encode(+x: Bool, -y: Bool, path: {x == y : Bool}) -> Code(x,y):
  %path : Code(x,_)
  reflexive(x)

def decode(+x: Bool, +y: Bool, c: Code(x,y)) -> {x == y : Bool}:
  match x y:
    case False{} False{}: {==}
    case True{} True{}: {==}
    case False{} True{}:
      match c:
    case True{} False{}:
      match c:

def reflexive_roundtrip(+x: Bool) -> {decode(x,x,reflexive(x)) == {==} : {x == x : Bool}}:
  match x:
    case False{}: {==}
    case True{}: {==}

def roundtrip(+x: Bool, +y: Bool, +path: {x == y : Bool}) ->
    {decode(x,y,encode(x,y,path)) == path : {x == y : Bool}}:
  %h@path : {decode(x,_,encode(x,_,h)) == h : {x == _ : Bool}}
  reflexive_roundtrip(x)

def single(+x: Bool, +y: Bool, +c: Code(x,y), +d: Code(x,y)) -> {c == d : Code(x,y)}:
  match x y:
    case False{} False{}:
      match c d:
        case Unit{} Unit{}: {==}
    case True{} True{}:
      match c d:
        case Unit{} Unit{}: {==}
    case False{} True{}:
      match c:
    case True{} False{}:
      match c:

# [proof->req~formalcd-naming~1]
def unique(+x: Bool, +y: Bool, +p: {x == y : Bool}, +q: {x == y : Bool}) -> {p == q : {x == y : Bool}}:
  Equal.trans({x == y : Bool},p,decode(x,y,encode(x,y,p)),q,
    Equal.sym({x == y : Bool},decode(x,y,encode(x,y,p)),p,roundtrip(x,y,p)),
    Equal.trans({x == y : Bool},decode(x,y,encode(x,y,p)),decode(x,y,encode(x,y,q)),q,
      Equal.cong(Code(x,y),{x == y : Bool},c => decode(x,y,c),encode(x,y,p),encode(x,y,q),single(x,y,encode(x,y,p),encode(x,y,q))),roundtrip(x,y,q)))

# A live equality to True suffices; evaluating the predicate again is unnecessary.
def true_cases(-x: Bool, path: {True{} == x : Bool}) ->
    @+p: {x == True{} : Bool} -> @+q: {x == True{} : Bool} -> {p == q : {x == True{} : Bool}}:
  %path : @+p: {_ == True{} : Bool} -> @+q: {_ == True{} : Bool} -> {p == q : {_ == True{} : Bool}}
  p => q => unique(True{},True{},p,q)

# [proof->req~formalcd-naming~1]
def true_unique(-x: Bool, +p: {x == True{} : Bool}, +q: {x == True{} : Bool}) -> {p == q : {x == True{} : Bool}}:
  true_cases(x,Equal.sym(Bool,x,True{},p))(p,q)
