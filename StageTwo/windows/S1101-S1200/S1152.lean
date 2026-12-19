import Direct300.Schedule

namespace Direct300.S1152

def slice : Slice := ⟨4349326335, 4352916749, 13398139509, 13409771480, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 224401 := by decide +kernel

def plan : Schedule 4349326335 4352916749 13398139509 13409771480 :=
  .leaf slice bounds.1

end Direct300.S1152
