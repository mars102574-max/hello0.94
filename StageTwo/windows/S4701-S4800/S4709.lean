import Direct300.Schedule

namespace Direct300.S4709

def slice : Slice := ⟨16641549377, 16644921261, 54818532086, 54830176036, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210743 := by decide +kernel

def plan : Schedule 16641549377 16644921261 54818532086 54830176036 :=
  .leaf slice bounds.1

end Direct300.S4709
