import Direct300.Schedule

namespace Direct300.S8186

def slice : Slice := ⟨28212565550, 28215857356, 95304544169, 95316188118, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205738 := by decide +kernel

def plan : Schedule 28212565550 28215857356 95304544169 95316188118 :=
  .leaf slice bounds.1

end Direct300.S8186
