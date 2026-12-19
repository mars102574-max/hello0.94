import Direct300.Schedule

namespace Direct300.S3121

def slice : Slice := ⟨11240945517, 11244379800, 36326615402, 36338260413, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214643 := by decide +kernel

def plan : Schedule 11240945517 11244379800 36326615402 36338260413 :=
  .leaf slice bounds.1

end Direct300.S3121
