import Direct300.Schedule

namespace Direct300.S1768

def slice : Slice := ⟨6539939117, 6543462967, 20570917643, 20582562655, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 220241 := by decide +kernel

def plan : Schedule 6539939117 6543462967 20570917643 20582562655 :=
  .leaf slice bounds.1

end Direct300.S1768
