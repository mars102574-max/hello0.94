import Direct300.Schedule

namespace Direct300.S3310

def slice : Slice := ⟨11889168722, 11892593993, 38527522182, 38539167193, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214080 := by decide +kernel

def plan : Schedule 11889168722 11892593993 38527522182 38539167193 :=
  .leaf slice bounds.1

end Direct300.S3310
