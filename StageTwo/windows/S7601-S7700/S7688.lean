import Direct300.Schedule

namespace Direct300.S7688

def slice : Slice := ⟨26571050311, 26574351019, 89505857365, 89517501317, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206295 := by decide +kernel

def plan : Schedule 26571050311 26574351019 89505857365 89517501317 :=
  .leaf slice bounds.1

end Direct300.S7688
