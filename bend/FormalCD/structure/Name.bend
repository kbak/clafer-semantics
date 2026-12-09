import Base

# Strings contain Unicode scalar values, exactly the ordinary String domain.
# The admission certificate is not part of name equality.
# [impl->req~formalcd-structure~1]
def scalar(+n: U32) -> Bool:
  Bool.and(U32.is_lt(n,1114112),Bool.or(U32.is_lt(n,55296),U32.is_ge(n,57344)))

def valid(text: String) -> Bool:
  match text:
    case SNil{}: True{}
    case SCon{Chr{n},tail}: Bool.and(scalar(n),valid(tail))

type Name is Data:
  Name{+text: String, +admitted: {valid(text) == True{} : Bool}}

def text(name: Name) -> String:
  match name:
    case Name{text,admitted}: text

def Same(-a: Name, -b: Name) -> Data:
  {text(a) == text(b) : String}

# [proof->req~formalcd-naming~1]
def refl(+name: Name) -> Same(name,name):
  {==}

def sym(+a: Name, +b: Name, h: Same(a,b)) -> Same(b,a):
  Equal.sym(String,text(a),text(b),h)

def trans(+a: Name, +b: Name, +c: Name, h: Same(a,b), k: Same(b,c)) -> Same(a,c):
  Equal.trans(String,text(a),text(b),text(c),h,k)

# [impl->req~formalcd-naming~1]
def inclusion() -> Name:
  Name{"isA",{==}}
