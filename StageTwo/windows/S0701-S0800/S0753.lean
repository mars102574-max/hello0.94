import Direct300.Schedule

namespace Direct300.S0753

def slice : Slice := ⟨2903331331, 2906994436, 8756983629, 8768615600, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 228945 := by decide +kernel

def plan : Schedule 2903331331 2906994436 8756983629 8768615600 :=
  .leaf slice bounds.1

end Direct300.S0753
