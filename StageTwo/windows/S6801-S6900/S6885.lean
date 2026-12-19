import Direct300.Schedule

namespace Direct300.S6885

def slice : Slice := ⟨23914372194, 23917688662, 80155765994, 80167409940, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 207280 := by decide +kernel

def plan : Schedule 23914372194 23917688662 80155765994 80167409940 :=
  .leaf slice bounds.1

end Direct300.S6885
