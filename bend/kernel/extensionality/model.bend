import Base

# This is a type-theory boundary witness, not the declaration representation.
# Ordinary is inhabited; a live Ghost would require a live proof of Empty.
type Domain is Data:
  Ordinary{}
  Ghost{impossible: Empty}

def left(x: Domain) -> Bool:
  True{}

def right(x: Domain) -> Bool:
  match x:
    case Ordinary{}:
      True{}
    case Ghost{impossible}:
      False{}

# Negative recursive types and erased self-application are admitted by Bend.
# The self-application below is only used dead, never as live Empty evidence.
type Loop is Type:
  Loop{apply: @-x: Loop -> Empty}

def unroll(x: Loop, -y: Loop) -> Empty:
  match x:
    case Loop{f}:
      f(y)

def discriminate(b: Bool) -> Type:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

def Extensionality(-A: Type, -B: Type) -> Type:
  @-f: (A -> B) -> @-g: (A -> B) -> (@x: A -> {f(x) == g(x) : B}) -> {f == g : A -> B}

# An erased field does not require a live proof of its type.
type ErasedCertificate<-P: Type> is Type:
  ErasedCertificate{value: Unit, -proof: P}
