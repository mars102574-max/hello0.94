import Direct300.Schedule

namespace Direct300.S7088

def slice : Slice := ⟨24587192365, 24590504668, 82519487723, 82531131673, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207019 := by decide +kernel

def plan : Schedule 24587192365 24590504668 82519487723 82531131673 :=
  .leaf slice bounds.1

end Direct300.S7088
