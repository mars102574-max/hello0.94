import Direct300.Schedule

namespace Direct300.S6906

def slice : Slice := ⟨23984013662, 23987329694, 80400288930, 80411932882, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207252 := by decide +kernel

def plan : Schedule 23984013662 23987329694 80400288930 80411932882 :=
  .leaf slice bounds.1

end Direct300.S6906
