import Direct300.Schedule

namespace Direct300.S5321

def slice : Slice := ⟨18699515155, 18702869019, 61944629121, 61956273073, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209617 := by decide +kernel

def plan : Schedule 18699515155 18702869019 61944629121 61956273073 :=
  .leaf slice bounds.1

end Direct300.S5321
