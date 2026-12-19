import Direct300.Schedule

namespace Direct300.S5520

def slice : Slice := ⟨19366397909, 19369746394, 64261775053, 64273419003, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209281 := by decide +kernel

def plan : Schedule 19366397909 19369746394 64261775053 64273419003 :=
  .leaf slice bounds.1

end Direct300.S5520
