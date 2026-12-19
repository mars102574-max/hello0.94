import Direct300.Schedule

namespace Direct300.S6758

def slice : Slice := ⟨23493010080, 23496329223, 78676984418, 78688628368, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207447 := by decide +kernel

def plan : Schedule 23493010080 23496329223 78676984418 78688628368 :=
  .leaf slice bounds.1

end Direct300.S6758
