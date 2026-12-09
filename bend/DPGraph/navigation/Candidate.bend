import Base

# The executable image combines membership through both original parallel links.
def combine(first: Bool, second: Bool) -> Bool:
  Bool.or(first,second)

def check(+target: Bool) -> Bool:
  combine(target,target)
