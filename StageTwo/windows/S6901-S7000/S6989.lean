import Direct300.Schedule

namespace Direct300.S6989

def slice : Slice := ⟨24259173875, 24262488193, 81366736732, 81378380682, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207145 := by decide +kernel

def plan : Schedule 24259173875 24262488193 81366736732 81378380682 :=
  .leaf slice bounds.1

end Direct300.S6989
