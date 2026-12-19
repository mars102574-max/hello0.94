import Direct300.Schedule

namespace Direct300.S3664

def slice : Slice := ⟨13098934309, 13102344113, 42649855521, 42661500528, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213113 := by decide +kernel

def plan : Schedule 13098934309 13102344113 42649855521 42661500528 :=
  .leaf slice bounds.1

end Direct300.S3664
