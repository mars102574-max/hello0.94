import Direct300.Schedule

namespace Direct300.S6458

def slice : Slice := ⟨22496290854, 22499616538, 75183799596, 75195443547, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207856 := by decide +kernel

def plan : Schedule 22496290854 22499616538 75183799596 75195443547 :=
  .leaf slice bounds.1

end Direct300.S6458
