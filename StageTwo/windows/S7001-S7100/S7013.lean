import Direct300.Schedule

namespace Direct300.S7013

def slice : Slice := ⟨24338711854, 24342025681, 81646191517, 81657835468, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207115 := by decide +kernel

def plan : Schedule 24338711854 24342025681 81646191517 81657835468 :=
  .leaf slice bounds.1

end Direct300.S7013
