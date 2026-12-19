import Direct300.Schedule

namespace Direct300.S7566

def slice : Slice := ⟨26168224359, 26171527343, 88085295537, 88096939486, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206437 := by decide +kernel

def plan : Schedule 26168224359 26171527343 88085295537 88096939486 :=
  .leaf slice bounds.1

end Direct300.S7566
