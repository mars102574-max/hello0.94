import Direct300.Schedule

namespace Direct300.S3669

def slice : Slice := ⟨13115982918, 13119392515, 42708080570, 42719725576, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 213100 := by decide +kernel

def plan : Schedule 13115982918 13119392515 42708080570 42719725576 :=
  .leaf slice bounds.1

end Direct300.S3669
