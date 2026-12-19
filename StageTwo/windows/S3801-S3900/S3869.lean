import Direct300.Schedule

namespace Direct300.S3869

def slice : Slice := ⟨13797096374, 13800497948, 45037082454, 45048727464, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212599 := by decide +kernel

def plan : Schedule 13797096374 13800497948 45037082454 45048727464 :=
  .leaf slice bounds.1

end Direct300.S3869
