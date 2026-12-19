import Direct300.Schedule

namespace Direct300.S7657

def slice : Slice := ⟨26468719178, 26472020461, 89144894933, 89156538883, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206331 := by decide +kernel

def plan : Schedule 26468719178 26472020461 89144894933 89156538883 :=
  .leaf slice bounds.1

end Direct300.S7657
