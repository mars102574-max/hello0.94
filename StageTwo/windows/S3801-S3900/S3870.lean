import Direct300.Schedule

namespace Direct300.S3870

def slice : Slice := ⟨13800497948, 13803899483, 45048727464, 45060372474, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212596 := by decide +kernel

def plan : Schedule 13800497948 13803899483 45048727464 45060372474 :=
  .leaf slice bounds.1

end Direct300.S3870
