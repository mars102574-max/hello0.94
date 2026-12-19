import Direct300.Schedule

namespace Direct300.S2108

def slice : Slice := ⟨7733113920, 7736609563, 24530220851, 24541865859, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 218478 := by decide +kernel

def plan : Schedule 7733113920 7736609563 24530220851 24541865859 :=
  .leaf slice bounds.1

end Direct300.S2108
