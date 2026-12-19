import Direct300.Schedule

namespace Direct300.S7797

def slice : Slice := ⟨26930719147, 26934017854, 90775047852, 90786691802, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206170 := by decide +kernel

def plan : Schedule 26930719147 26934017854 90775047852 90786691802 :=
  .leaf slice bounds.1

end Direct300.S7797
