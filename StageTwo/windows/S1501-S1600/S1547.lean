import Direct300.Schedule

namespace Direct300.S1547

def slice : Slice := ⟨5758816406, 5762361969, 17997370560, 18009015570, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 221598 := by decide +kernel

def plan : Schedule 5758816406 5762361969 17997370560 18009015570 :=
  .leaf slice bounds.1

end Direct300.S1547
