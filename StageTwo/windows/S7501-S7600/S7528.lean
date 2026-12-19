import Direct300.Schedule

namespace Direct300.S7528

def slice : Slice := ⟨26042696989, 26046000690, 87642825461, 87654469409, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206482 := by decide +kernel

def plan : Schedule 26042696989 26046000690 87642825461 87654469409 :=
  .leaf slice bounds.1

end Direct300.S7528
