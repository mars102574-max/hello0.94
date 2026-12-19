import Direct300.Schedule

namespace Direct300.S8588

def slice : Slice := ⟨29534502761, 29537787799, 99985411829, 99997055779, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205315 := by decide +kernel

def plan : Schedule 29534502761 29537787799 99985411829 99997055779 :=
  .leaf slice bounds.1

end Direct300.S8588
