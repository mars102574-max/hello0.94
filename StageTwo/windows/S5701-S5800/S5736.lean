import Direct300.Schedule

namespace Direct300.S5736

def slice : Slice := ⟨20089063890, 20092406770, 66776868125, 66788512074, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208930 := by decide +kernel

def plan : Schedule 20089063890 20092406770 66776868125 66788512074 :=
  .leaf slice bounds.1

end Direct300.S5736
