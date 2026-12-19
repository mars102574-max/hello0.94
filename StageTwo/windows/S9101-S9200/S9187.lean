import Direct300.Schedule

namespace Direct300.S9187

def slice : Slice := ⟨31499373665, 31502649230, 106960137525, 106971781473, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204723 := by decide +kernel

def plan : Schedule 31499373665 31502649230 106960137525 106971781473 :=
  .leaf slice bounds.1

end Direct300.S9187
