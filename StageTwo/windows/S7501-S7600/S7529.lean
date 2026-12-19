import Direct300.Schedule

namespace Direct300.S7529

def slice : Slice := ⟨26046000690, 26049304373, 87654469409, 87666113361, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206481 := by decide +kernel

def plan : Schedule 26046000690 26049304373 87654469409 87666113361 :=
  .leaf slice bounds.1

end Direct300.S7529
