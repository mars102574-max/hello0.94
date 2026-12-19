import Direct300.Schedule

namespace Direct300.S3558

def slice : Slice := ⟨12737257986, 12740672245, 41415484520, 41427129530, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213392 := by decide +kernel

def plan : Schedule 12737257986 12740672245 41415484520 41427129530 :=
  .leaf slice bounds.1

end Direct300.S3558
