import Direct300.Schedule

namespace Direct300.S6628

def slice : Slice := ⟨23061339055, 23064660993, 77163270995, 77174914945, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207622 := by decide +kernel

def plan : Schedule 23061339055 23064660993 77163270995 77174914945 :=
  .leaf slice bounds.1

end Direct300.S6628
