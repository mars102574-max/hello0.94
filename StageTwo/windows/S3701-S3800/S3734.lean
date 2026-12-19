import Direct300.Schedule

namespace Direct300.S3734

def slice : Slice := ⟨13337521412, 13340928351, 43465006181, 43476651191, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212934 := by decide +kernel

def plan : Schedule 13337521412 13340928351 43465006181 43476651191 :=
  .leaf slice bounds.1

end Direct300.S3734
