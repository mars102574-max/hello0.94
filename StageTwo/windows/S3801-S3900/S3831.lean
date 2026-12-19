import Direct300.Schedule

namespace Direct300.S3831

def slice : Slice := ⟨13667807576, 13671210639, 44594572095, 44606217104, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212692 := by decide +kernel

def plan : Schedule 13667807576 13671210639 44594572095 44606217104 :=
  .leaf slice bounds.1

end Direct300.S3831
