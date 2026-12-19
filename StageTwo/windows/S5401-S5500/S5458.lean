import Direct300.Schedule

namespace Direct300.S5458

def slice : Slice := ⟨19158739897, 19162090035, 63539850190, 63551494140, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209384 := by decide +kernel

def plan : Schedule 19158739897 19162090035 63539850190 63551494140 :=
  .leaf slice bounds.1

end Direct300.S5458
