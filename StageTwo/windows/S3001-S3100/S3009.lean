import Direct300.Schedule

namespace Direct300.S3009

def slice : Slice := ⟨10855990110, 10859430018, 35022374346, 35034019354, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214995 := by decide +kernel

def plan : Schedule 10855990110 10859430018 35022374346 35034019354 :=
  .leaf slice bounds.1

end Direct300.S3009
