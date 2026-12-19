import Direct300.Schedule

namespace Direct300.S1860

def slice : Slice := ⟨6863757594, 6867273263, 21642258513, 21653903522, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219730 := by decide +kernel

def plan : Schedule 6863757594 6867273263 21642258513 21653903522 :=
  .leaf slice bounds.1

end Direct300.S1860
