import Direct300.Schedule

namespace Direct300.S5660

def slice : Slice := ⟨19834930291, 19838275117, 65891927970, 65903571921, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209052 := by decide +kernel

def plan : Schedule 19834930291 19838275117 65891927970 65903571921 :=
  .leaf slice bounds.1

end Direct300.S5660
