import Base
import ./Data.bend as Syntax
import ./Context.bend as Context
import ./Forest.bend as Forest
import ./Traversal.bend as Traversal

# The candidate traverses the actual declared child forest. The mutation drops
# those children while leaving every source declaration and sibling intact.
# [impl->req~clafer-finite-traversal~1]
def children(forest: Forest.Forest) -> Forest.Forest:
  forest

def entries(declaration: Syntax.Declaration,child_forest: Forest.Forest,siblings: Forest.Forest,parent: Maybe<&2,Context.DeclId>,depth: Nat) -> List<&2,Traversal.Located>:
  Traversal.entries(Forest.Branch{declaration,children(child_forest),siblings},parent,depth)
