import Direct300.Schedule

namespace Direct300.S1607

def slice : Slice := ⟨5971365564, 5974904913, 18696071126, 18707716137, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 221210 := by decide +kernel

def plan : Schedule 5971365564 5974904913 18696071126 18707716137 :=
  .leaf slice bounds.1

end Direct300.S1607
