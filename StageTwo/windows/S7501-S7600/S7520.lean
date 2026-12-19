import Direct300.Schedule

namespace Direct300.S7520

def slice : Slice := ⟨26016266697, 26019570550, 87549673866, 87561317816, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206491 := by decide +kernel

def plan : Schedule 26016266697 26019570550 87549673866 87561317816 :=
  .leaf slice bounds.1

end Direct300.S7520
