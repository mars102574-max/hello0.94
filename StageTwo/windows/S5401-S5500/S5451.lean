import Direct300.Schedule

namespace Direct300.S5451

def slice : Slice := ⟨19135288183, 19138638508, 63458342545, 63469986493, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209396 := by decide +kernel

def plan : Schedule 19135288183 19138638508 63458342545 63469986493 :=
  .leaf slice bounds.1

end Direct300.S5451
