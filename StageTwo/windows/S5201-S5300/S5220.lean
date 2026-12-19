import Direct300.Schedule

namespace Direct300.S5220

def slice : Slice := ⟨18360631951, 18363988628, 60768590233, 60780234181, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209793 := by decide +kernel

def plan : Schedule 18360631951 18363988628 60768590233 60780234181 :=
  .leaf slice bounds.1

end Direct300.S5220
