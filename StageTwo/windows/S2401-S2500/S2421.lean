import Direct300.Schedule

namespace Direct300.S2421

def slice : Slice := ⟨8823749191, 8827222943, 28175108802, 28186753811, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217110 := by decide +kernel

def plan : Schedule 8823749191 8827222943 28175108802 28186753811 :=
  .leaf slice bounds.1

end Direct300.S2421
