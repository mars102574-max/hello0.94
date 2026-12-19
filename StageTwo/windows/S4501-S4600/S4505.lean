import Direct300.Schedule

namespace Direct300.S4505

def slice : Slice := ⟨15953016097, 15956394560, 52443166406, 52454810357, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211154 := by decide +kernel

def plan : Schedule 15953016097 15956394560 52443166406 52454810357 :=
  .leaf slice bounds.1

end Direct300.S4505
