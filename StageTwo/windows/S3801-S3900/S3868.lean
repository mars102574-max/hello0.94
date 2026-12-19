import Direct300.Schedule

namespace Direct300.S3868

def slice : Slice := ⟨13793694761, 13797096374, 45025437444, 45037082454, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212601 := by decide +kernel

def plan : Schedule 13793694761 13797096374 45025437444 45037082454 :=
  .leaf slice bounds.1

end Direct300.S3868
