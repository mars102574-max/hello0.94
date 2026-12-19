import Direct300.Schedule

namespace Direct300.S3593

def slice : Slice := ⟨12856731728, 12860144500, 41823059852, 41834704861, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213299 := by decide +kernel

def plan : Schedule 12856731728 12860144500 41823059852 41834704861 :=
  .leaf slice bounds.1

end Direct300.S3593
