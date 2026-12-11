import Base
import ./checker.bend as Checker
import ./model.bend as Model

# [utest->req~clafer-checker-witnesses~1]
def no_camera() -> {Checker.check([0n], Model.Optional{}) == True{} : Bool}:
  {==}

def one_camera() -> {Checker.check([1n], Model.Optional{}) == True{} : Bool}:
  {==}

def two_cameras() -> {Checker.check([2n], Model.Optional{}) == False{} : Bool}:
  {==}

def balanced() -> {Checker.check([1n, 1n], Model.Mandatory{}) == True{} : Bool}:
  {==}

def unbalanced() -> {Checker.check([2n, 0n], Model.Mandatory{}) == False{} : Bool}:
  {==}

def empty() -> {Checker.check([], Model.Mandatory{}) == True{} : Bool}:
  {==}
