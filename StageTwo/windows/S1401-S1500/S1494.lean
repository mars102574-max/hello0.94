import Direct300.Schedule

namespace Direct300.S1494

def slice : Slice := ⟨5570748319, 5574299594, 17380185061, 17391830072, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 221955 := by decide +kernel

def plan : Schedule 5570748319 5574299594 17380185061 17391830072 :=
  .leaf slice bounds.1

end Direct300.S1494
