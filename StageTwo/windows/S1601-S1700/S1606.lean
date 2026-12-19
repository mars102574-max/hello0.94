import Direct300.Schedule

namespace Direct300.S1606

def slice : Slice := ⟨5967826114, 5971365564, 18684426117, 18696071126, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221216 := by decide +kernel

def plan : Schedule 5967826114 5971365564 18684426117 18696071126 :=
  .leaf slice bounds.1

end Direct300.S1606
