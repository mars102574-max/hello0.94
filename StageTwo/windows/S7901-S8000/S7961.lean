import Direct300.Schedule

namespace Direct300.S7961

def slice : Slice := ⟨27471465437, 27474761190, 92684655553, 92696299502, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205985 := by decide +kernel

def plan : Schedule 27471465437 27474761190 92684655553 92696299502 :=
  .leaf slice bounds.1

end Direct300.S7961
