import Direct300.Schedule

namespace Direct300.S5739

def slice : Slice := ⟨20099092454, 20102435257, 66811799974, 66823443922, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208926 := by decide +kernel

def plan : Schedule 20099092454 20102435257 66811799974 66823443922 :=
  .leaf slice bounds.1

end Direct300.S5739
