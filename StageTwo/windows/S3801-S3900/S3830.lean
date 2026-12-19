import Direct300.Schedule

namespace Direct300.S3830

def slice : Slice := ⟨13664404474, 13667807576, 44582927087, 44594572095, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212694 := by decide +kernel

def plan : Schedule 13664404474 13667807576 44582927087 44594572095 :=
  .leaf slice bounds.1

end Direct300.S3830
