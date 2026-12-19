import Direct300.Schedule

namespace Direct300.S3840

def slice : Slice := ⟨13698433727, 13701836436, 44699377179, 44711022188, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212670 := by decide +kernel

def plan : Schedule 13698433727 13701836436 44699377179 44711022188 :=
  .leaf slice bounds.1

end Direct300.S3840
