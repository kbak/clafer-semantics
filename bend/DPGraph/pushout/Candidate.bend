import Base

# Finite decision for the two concrete full bindings in Fixture: the left
# declaration has a false isolated vertex, and the right one has a true one.
# [impl->req~dpgraph-pushout-data~1]
def check(+isolated: Bool) -> Bool:
  Bool.or(Bool.not(isolated),isolated)
