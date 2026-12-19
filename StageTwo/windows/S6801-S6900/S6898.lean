import Direct300.Schedule

namespace Direct300.S6898

def slice : Slice := ⟨23957484661, 23960800859, 80307137335, 80318781285, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207263 := by decide +kernel

def plan : Schedule 23957484661 23960800859 80307137335 80318781285 :=
  .leaf slice bounds.1

end Direct300.S6898
