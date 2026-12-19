import Direct300.Schedule

namespace Direct300.S9063

def slice : Slice := ⟨31093084785, 31096362256, 105516287798, 105527931749, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204842 := by decide +kernel

def plan : Schedule 31093084785 31096362256 105516287798 105527931749 :=
  .leaf slice bounds.1

end Direct300.S9063
