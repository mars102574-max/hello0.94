import Direct300.Schedule

namespace Direct300.S7488

def slice : Slice := ⟨25910533389, 25913837849, 87177067486, 87188711434, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206529 := by decide +kernel

def plan : Schedule 25910533389 25913837849 87177067486 87188711434 :=
  .leaf slice bounds.1

end Direct300.S7488
