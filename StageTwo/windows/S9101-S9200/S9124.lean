import Direct300.Schedule

namespace Direct300.S9124

def slice : Slice := ⟨31292982223, 31296258752, 106226568714, 106238212660, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 204784 := by decide +kernel

def plan : Schedule 31292982223 31296258752 106226568714 106238212660 :=
  .leaf slice bounds.1

end Direct300.S9124
