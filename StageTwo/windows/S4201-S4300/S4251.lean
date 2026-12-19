import Direct300.Schedule

namespace Direct300.S4251

def slice : Slice := ⟨15093757140, 15097144570, 49485476055, 49497121064, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211715 := by decide +kernel

def plan : Schedule 15093757140 15097144570 49485476055 49497121064 :=
  .leaf slice bounds.1

end Direct300.S4251
