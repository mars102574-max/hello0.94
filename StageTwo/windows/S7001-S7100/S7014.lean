import Direct300.Schedule

namespace Direct300.S7014

def slice : Slice := ⟨24342025681, 24345339487, 81657835468, 81669479417, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207113 := by decide +kernel

def plan : Schedule 24342025681 24345339487 81657835468 81669479417 :=
  .leaf slice bounds.1

end Direct300.S7014
