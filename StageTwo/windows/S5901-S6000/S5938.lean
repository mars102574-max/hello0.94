import Direct300.Schedule

namespace Direct300.S5938

def slice : Slice := ⟨20763816128, 20767153970, 69128945904, 69140589854, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208616 := by decide +kernel

def plan : Schedule 20763816128 20767153970 69128945904 69140589854 :=
  .leaf slice bounds.1

end Direct300.S5938
