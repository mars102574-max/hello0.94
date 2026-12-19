import Direct300.Schedule

namespace Direct300.S2505

def slice : Slice := ⟨9115320855, 9118789255, 29153289593, 29164934603, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216775 := by decide +kernel

def plan : Schedule 9115320855 9118789255 29153289593 29164934603 :=
  .leaf slice bounds.1

end Direct300.S2505
