import Direct300.Schedule

namespace Direct300.S3311

def slice : Slice := ⟨11892593993, 11896019217, 38539167193, 38550812202, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214077 := by decide +kernel

def plan : Schedule 11892593993 11896019217 38539167193 38550812202 :=
  .leaf slice bounds.1

end Direct300.S3311
