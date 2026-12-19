import Direct300.Schedule

namespace Direct300.S5933

def slice : Slice := ⟨20747126552, 20750464516, 69070726160, 69082370109, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208623 := by decide +kernel

def plan : Schedule 20747126552 20750464516 69070726160 69082370109 :=
  .leaf slice bounds.1

end Direct300.S5933
