import Direct300.Schedule

namespace Direct300.S1546

def slice : Slice := ⟨5755270738, 5758816406, 17985725552, 17997370560, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 221605 := by decide +kernel

def plan : Schedule 5755270738 5758816406 17985725552 17997370560 :=
  .leaf slice bounds.1

end Direct300.S1546
