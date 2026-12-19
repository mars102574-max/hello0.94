import Direct300.Schedule

namespace Direct300.S0783

def slice : Slice := ⟨3013125182, 3016781489, 9105942720, 9117574689, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 228520 := by decide +kernel

def plan : Schedule 3013125182 3016781489 9105942720 9117574689 :=
  .leaf slice bounds.1

end Direct300.S0783
