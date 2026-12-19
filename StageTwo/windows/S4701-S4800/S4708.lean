import Direct300.Schedule

namespace Direct300.S4708

def slice : Slice := ⟨16638177461, 16641549377, 54806888135, 54818532086, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210745 := by decide +kernel

def plan : Schedule 16638177461 16641549377 54806888135 54818532086 :=
  .leaf slice bounds.1

end Direct300.S4708
