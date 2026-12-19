import Direct300.Schedule

namespace Direct300.S3674

def slice : Slice := ⟨13133030493, 13136439885, 42766305614, 42777950625, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213087 := by decide +kernel

def plan : Schedule 13133030493 13136439885 42766305614 42777950625 :=
  .leaf slice bounds.1

end Direct300.S3674
