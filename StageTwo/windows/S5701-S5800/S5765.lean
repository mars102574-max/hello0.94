import Direct300.Schedule

namespace Direct300.S5765

def slice : Slice := ⟨20185997108, 20189339253, 67114542657, 67126186608, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208885 := by decide +kernel

def plan : Schedule 20185997108 20189339253 67114542657 67126186608 :=
  .leaf slice bounds.1

end Direct300.S5765
