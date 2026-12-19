import Direct300.Schedule

namespace Direct300.S5766

def slice : Slice := ⟨20189339253, 20192681373, 67126186608, 67137830559, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208883 := by decide +kernel

def plan : Schedule 20189339253 20192681373 67126186608 67137830559 :=
  .leaf slice bounds.1

end Direct300.S5766
