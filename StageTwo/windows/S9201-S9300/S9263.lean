import Direct300.Schedule

namespace Direct300.S9263

def slice : Slice := ⟨31748273306, 31751547717, 107845077681, 107856721628, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204651 := by decide +kernel

def plan : Schedule 31748273306 31751547717 107845077681 107856721628 :=
  .leaf slice bounds.1

end Direct300.S9263
