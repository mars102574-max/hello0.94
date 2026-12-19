import Direct300.Schedule

namespace Direct300.S3032

def slice : Slice := ⟨10935095066, 10938533801, 35290209560, 35301854572, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214921 := by decide +kernel

def plan : Schedule 10935095066 10938533801 35290209560 35301854572 :=
  .leaf slice bounds.1

end Direct300.S3032
