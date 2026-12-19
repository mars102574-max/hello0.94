import Direct300.Schedule

namespace Direct300.S8453

def slice : Slice := ⟨29090871171, 29094158443, 98413478661, 98425122611, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205455 := by decide +kernel

def plan : Schedule 29090871171 29094158443 98413478661 98425122611 :=
  .leaf slice bounds.1

end Direct300.S8453
