import Direct300.Schedule

namespace Direct300.S1799

def slice : Slice := ⟨6649136206, 6652657248, 20931912938, 20943557947, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220066 := by decide +kernel

def plan : Schedule 6649136206 6652657248 20931912938 20943557947 :=
  .leaf slice bounds.1

end Direct300.S1799
