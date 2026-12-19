import Direct300.Schedule

namespace Direct300.S7761

def slice : Slice := ⟨26811953540, 26815252905, 90355865671, 90367509622, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206211 := by decide +kernel

def plan : Schedule 26811953540 26815252905 90355865671 90367509622 :=
  .leaf slice bounds.1

end Direct300.S7761
