import Direct300.Schedule

namespace Direct300.S4664

def slice : Slice := ⟨16489781894, 16493155202, 54294554362, 54306198312, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210832 := by decide +kernel

def plan : Schedule 16489781894 16493155202 54294554362 54306198312 :=
  .leaf slice bounds.1

end Direct300.S4664
