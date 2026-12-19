import Direct300.Schedule

namespace Direct300.S4650

def slice : Slice := ⟨16442552234, 16445925989, 54131539070, 54143183022, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210860 := by decide +kernel

def plan : Schedule 16442552234 16445925989 54131539070 54143183022 :=
  .leaf slice bounds.1

end Direct300.S4650
