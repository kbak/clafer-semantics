import Base

# B.4 Definitions 7–8: preserve the supplied target equality itself.
# The ordinary-set correspondence makes this exactly symbol injectivity.
# [impl->req~formalcd-signature-extension~1]
def Reflect(-A: Data, -B: Data, -f: A -> B) -> Type:
  @+x: A -> @+y: A -> @+e: {f(x) == f(y) : B} ->
    &p: {x == y : A} -> {Equal.cong(A,B,f,x,y,p) == e : {f(x) == f(y) : B}}

def identity(-A: Data, x: A) -> A:
  x

def identity_path(-A: Data, -x: A, -y: A, +e: {x == y : A}) ->
    {Equal.cong(A,A,z => z,x,y,e) == e : {x == y : A}}:
  %p@e : {Equal.cong(A,A,z => z,x,_,p) == p : {x == _ : A}}
  {==}

# [proof->req~formalcd-signature-extension~1]
def identity_reflect(-A: Data) -> Reflect(A,A,z => z):
  x => y => e => (e,identity_path(A,x,y,e))

def left(-A: Data, -B: Data, x: A) -> Either<&2,&2,A,B>:
  Inl{x}

def LeftPath(-A: Data, -B: Data, -x: A, z: Either<&2,&2,A,B>, e: {Inl{x} == z : Either<&2,&2,A,B>}) -> Type:
  match z:
    case Inl{y}:
      &p: {x == y : A} ->
        {Equal.cong(A,Either<&2,&2,A,B>,y => Inl{y},x,y,p) == e : {Inl{x} == Inl{y} : Either<&2,&2,A,B>}}
    case Inr{y}:
      Unit

def left_path(-A: Data, -B: Data, -x: A, -z: Either<&2,&2,A,B>, +e: {Inl{x} == z : Either<&2,&2,A,B>}) -> LeftPath(A,B,x,z,e):
  %p@e : LeftPath(A,B,x,_,p)
  ({==},{==})

# [proof->req~formalcd-signature-extension~1]
def left_reflect(-A: Data, -B: Data) -> Reflect(A,Either<&2,&2,A,B>,x => Inl{x}):
  x => y => e => left_path(A,B,x,Inl{y},e)
