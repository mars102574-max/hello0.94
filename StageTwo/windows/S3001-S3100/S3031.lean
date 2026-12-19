import Direct300.Schedule

namespace Direct300.S3031

def slice : Slice := ⟨10931656281, 10935095066, 35278564551, 35290209560, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214925 := by decide +kernel

def plan : Schedule 10931656281 10935095066 35278564551 35290209560 :=
  .leaf slice bounds.1

end Direct300.S3031
