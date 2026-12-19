import Direct300.Schedule

namespace Direct300.S1257

def slice : Slice := ⟨4725802657, 4729382502, 14620317826, 14631962835, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 223741 := by decide +kernel

def plan : Schedule 4725802657 4729382502 14620317826 14631962835 :=
  .leaf slice bounds.1

end Direct300.S1257
