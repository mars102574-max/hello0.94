import Direct300.Schedule

namespace Direct300.S5638

def slice : Slice := ⟨19761337598, 19764682992, 65635761085, 65647405035, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209088 := by decide +kernel

def plan : Schedule 19761337598 19764682992 65635761085 65647405035 :=
  .leaf slice bounds.1

end Direct300.S5638
