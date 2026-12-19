import Direct300.Schedule

namespace Direct300.S8180

def slice : Slice := ⟨28192814352, 28196106262, 95234680473, 95246324423, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205745 := by decide +kernel

def plan : Schedule 28192814352 28196106262 95234680473 95246324423 :=
  .leaf slice bounds.1

end Direct300.S8180
