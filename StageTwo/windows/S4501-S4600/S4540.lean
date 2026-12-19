import Direct300.Schedule

namespace Direct300.S4540

def slice : Slice := ⟨16071242690, 16074620001, 52850704636, 52862348584, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 211082 := by decide +kernel

def plan : Schedule 16071242690 16074620001 52850704636 52862348584 :=
  .leaf slice bounds.1

end Direct300.S4540
