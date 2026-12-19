import Direct300.Schedule

namespace Direct300.S1256

def slice : Slice := ⟨4722222680, 4725802657, 14608672819, 14620317826, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 223749 := by decide +kernel

def plan : Schedule 4722222680 4725802657 14608672819 14620317826 :=
  .leaf slice bounds.1

end Direct300.S1256
