import Direct300.Schedule

namespace Direct300.S2795

def slice : Slice := ⟨10118639438, 10122090757, 32530342328, 32541987337, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215708 := by decide +kernel

def plan : Schedule 10118639438 10122090757 32530342328 32541987337 :=
  .leaf slice bounds.1

end Direct300.S2795
