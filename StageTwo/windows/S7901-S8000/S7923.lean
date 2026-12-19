import Direct300.Schedule

namespace Direct300.S7923

def slice : Slice := ⟨27346213602, 27349510033, 92242185477, 92253829424, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206027 := by decide +kernel

def plan : Schedule 27346213602 27349510033 92242185477 92253829424 :=
  .leaf slice bounds.1

end Direct300.S7923
