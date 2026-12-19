import Direct300.Schedule

namespace Direct300.S0769

def slice : Slice := ⟨2961913435, 2965572878, 8943095145, 8954727115, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 228716 := by decide +kernel

def plan : Schedule 2961913435 2965572878 8943095145 8954727115 :=
  .leaf slice bounds.1

end Direct300.S0769
