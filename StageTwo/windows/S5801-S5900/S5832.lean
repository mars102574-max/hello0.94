import Direct300.Schedule

namespace Direct300.S5832

def slice : Slice := ⟨20409865164, 20413205626, 67894687270, 67906331220, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208779 := by decide +kernel

def plan : Schedule 20409865164 20413205626 67894687270 67906331220 :=
  .leaf slice bounds.1

end Direct300.S5832
