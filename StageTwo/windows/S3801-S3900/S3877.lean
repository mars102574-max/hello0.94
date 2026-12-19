import Direct300.Schedule

namespace Direct300.S3877

def slice : Slice := ⟨13824307874, 13827709136, 45130242529, 45141887538, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212579 := by decide +kernel

def plan : Schedule 13824307874 13827709136 45130242529 45141887538 :=
  .leaf slice bounds.1

end Direct300.S3877
