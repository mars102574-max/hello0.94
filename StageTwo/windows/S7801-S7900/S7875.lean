import Direct300.Schedule

namespace Direct300.S7875

def slice : Slice := ⟨27187963785, 27191261079, 91683275903, 91694919853, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206081 := by decide +kernel

def plan : Schedule 27187963785 27191261079 91683275903 91694919853 :=
  .leaf slice bounds.1

end Direct300.S7875
