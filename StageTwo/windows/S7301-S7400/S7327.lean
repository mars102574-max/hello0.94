import Direct300.Schedule

namespace Direct300.S7327

def slice : Slice := ⟨25378265084, 25381572645, 85302391631, 85314035580, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206723 := by decide +kernel

def plan : Schedule 25378265084 25381572645 85302391631 85314035580 :=
  .leaf slice bounds.1

end Direct300.S7327
