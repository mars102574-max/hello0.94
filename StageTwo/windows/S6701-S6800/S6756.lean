import Direct300.Schedule

namespace Direct300.S6756

def slice : Slice := ⟨23486371730, 23489690915, 78653696520, 78665340467, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207450 := by decide +kernel

def plan : Schedule 23486371730 23489690915 78653696520 78665340467 :=
  .leaf slice bounds.1

end Direct300.S6756
