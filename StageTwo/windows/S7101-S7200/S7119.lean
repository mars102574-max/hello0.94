import Direct300.Schedule

namespace Direct300.S7119

def slice : Slice := ⟨24689864375, 24693176053, 82880450155, 82892094102, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206980 := by decide +kernel

def plan : Schedule 24689864375 24693176053 82880450155 82892094102 :=
  .leaf slice bounds.1

end Direct300.S7119
