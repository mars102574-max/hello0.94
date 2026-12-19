import Direct300.Schedule

namespace Direct300.S3008

def slice : Slice := ⟨10852550151, 10855990110, 35010729336, 35022374346, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214998 := by decide +kernel

def plan : Schedule 10852550151 10855990110 35010729336 35022374346 :=
  .leaf slice bounds.1

end Direct300.S3008
