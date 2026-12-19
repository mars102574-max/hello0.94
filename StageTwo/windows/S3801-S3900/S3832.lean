import Direct300.Schedule

namespace Direct300.S3832

def slice : Slice := ⟨13671210639, 13674613663, 44606217104, 44617862113, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212689 := by decide +kernel

def plan : Schedule 13671210639 13674613663 44606217104 44617862113 :=
  .leaf slice bounds.1

end Direct300.S3832
