import Direct300.Schedule

namespace Direct300.S5475

def slice : Slice := ⟨19215688592, 19219038274, 63737797331, 63749441281, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209356 := by decide +kernel

def plan : Schedule 19215688592 19219038274 63737797331 63749441281 :=
  .leaf slice bounds.1

end Direct300.S5475
