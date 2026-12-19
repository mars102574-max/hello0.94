import Direct300.Schedule

namespace Direct300.S5422

def slice : Slice := ⟨19038117038, 19041468145, 63120668011, 63132311963, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209445 := by decide +kernel

def plan : Schedule 19038117038 19041468145 63120668011 63132311963 :=
  .leaf slice bounds.1

end Direct300.S5422
