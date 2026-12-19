import Direct300.Schedule

namespace Direct300.S3213

def slice : Slice := ⟨11556695566, 11560125389, 37397956270, 37409601276, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 214364 := by decide +kernel

def plan : Schedule 11556695566 11560125389 37397956270 37409601276 :=
  .leaf slice bounds.1

end Direct300.S3213
