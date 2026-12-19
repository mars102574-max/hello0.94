import Direct300.Schedule

namespace Direct300.S7097

def slice : Slice := ⟨24617002364, 24620314485, 82624283268, 82635927217, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207008 := by decide +kernel

def plan : Schedule 24617002364 24620314485 82624283268 82635927217 :=
  .leaf slice bounds.1

end Direct300.S7097
