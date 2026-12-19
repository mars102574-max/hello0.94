import Direct300.Schedule

namespace Direct300.S7074

def slice : Slice := ⟨24540818002, 24544130588, 82356472431, 82368116380, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207037 := by decide +kernel

def plan : Schedule 24540818002 24544130588 82356472431 82368116380 :=
  .leaf slice bounds.1

end Direct300.S7074
