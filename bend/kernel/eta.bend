# Minimal constructor-field regression for bendlang/bend#1623 and Clafer #222.
type Box<-A: Type, -B: Type> is Type:
  Box{apply: A -> B}

def wrap(-A: Type, -B: Type, box: Box<A,B>) -> Box<A,B>:
  match box:
    case Box{f}:
      Box{x => f(x)}

# [itest->req~lean-validation~1]
def boxed_eta(-A: Type, -B: Type, box: Box<A,B>) -> {wrap(A,B,box) == box : Box<A,B>}:
  match box:
    case Box{f}:
      {==}
