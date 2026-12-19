import Direct300.Schedule

namespace Direct300.S3024

def slice : Slice := ⟨10907583360, 10911022501, 35197049487, 35208694495, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214947 := by decide +kernel

def plan : Schedule 10907583360 10911022501 35197049487 35208694495 :=
  .leaf slice bounds.1

end Direct300.S3024
