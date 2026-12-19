import Direct300.Schedule

namespace Direct300.S4026

def slice : Slice := ⟨14330672930, 14334068515, 46865348935, 46876993945, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212225 := by decide +kernel

def plan : Schedule 14330672930 14334068515 46865348935 46876993945 :=
  .leaf slice bounds.1

end Direct300.S4026
