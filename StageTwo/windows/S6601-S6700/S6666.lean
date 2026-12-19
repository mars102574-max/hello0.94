import Direct300.Schedule

namespace Direct300.S6666

def slice : Slice := ⟨23187557452, 23190878567, 77605741073, 77617385023, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207570 := by decide +kernel

def plan : Schedule 23187557452 23190878567 77605741073 77617385023 :=
  .leaf slice bounds.1

end Direct300.S6666
