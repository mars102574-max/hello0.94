import Direct300.Schedule

namespace Direct300.S2180

def slice : Slice := ⟨7984609657, 7988099965, 25368661530, 25380306540, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218145 := by decide +kernel

def plan : Schedule 7984609657 7988099965 25368661530 25380306540 :=
  .leaf slice bounds.1

end Direct300.S2180
