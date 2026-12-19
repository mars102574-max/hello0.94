import Direct300.Schedule

namespace Direct300.S5846

def slice : Slice := ⟨20456629362, 20459969475, 68057702559, 68069346509, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208758 := by decide +kernel

def plan : Schedule 20456629362 20459969475 68057702559 68069346509 :=
  .leaf slice bounds.1

end Direct300.S5846
