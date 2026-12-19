import Direct300.Schedule

namespace Direct300.S3126

def slice : Slice := ⟨11258116438, 11261550475, 36384840447, 36396485458, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214628 := by decide +kernel

def plan : Schedule 11258116438 11261550475 36384840447 36396485458 :=
  .leaf slice bounds.1

end Direct300.S3126
