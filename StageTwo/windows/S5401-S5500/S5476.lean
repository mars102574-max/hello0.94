import Direct300.Schedule

namespace Direct300.S5476

def slice : Slice := ⟨19219038274, 19222387930, 63749441281, 63761085231, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209354 := by decide +kernel

def plan : Schedule 19219038274 19222387930 63749441281 63761085231 :=
  .leaf slice bounds.1

end Direct300.S5476
