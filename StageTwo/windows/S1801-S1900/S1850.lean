import Direct300.Schedule

namespace Direct300.S1850

def slice : Slice := ⟨6828596136, 6832112673, 21525808418, 21537453429, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 219784 := by decide +kernel

def plan : Schedule 6828596136 6832112673 21525808418 21537453429 :=
  .leaf slice bounds.1

end Direct300.S1850
