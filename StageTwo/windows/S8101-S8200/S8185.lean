import Direct300.Schedule

namespace Direct300.S8185

def slice : Slice := ⟨28209273727, 28212565550, 95292900219, 95304544169, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205739 := by decide +kernel

def plan : Schedule 28209273727 28212565550 95292900219 95304544169 :=
  .leaf slice bounds.1

end Direct300.S8185
