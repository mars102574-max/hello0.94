import Direct300.Schedule

namespace Direct300.S4842

def slice : Slice := ⟨17089736355, 17093104115, 56367177356, 56378821306, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210485 := by decide +kernel

def plan : Schedule 17089736355 17093104115 56367177356 56378821306 :=
  .leaf slice bounds.1

end Direct300.S4842
