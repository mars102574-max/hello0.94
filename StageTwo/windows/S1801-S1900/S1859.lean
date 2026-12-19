import Direct300.Schedule

namespace Direct300.S1859

def slice : Slice := ⟨6860241838, 6863757594, 21630613502, 21642258513, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 219735 := by decide +kernel

def plan : Schedule 6860241838 6863757594 21630613502 21642258513 :=
  .leaf slice bounds.1

end Direct300.S1859
