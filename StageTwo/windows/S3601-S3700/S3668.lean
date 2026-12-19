import Direct300.Schedule

namespace Direct300.S3668

def slice : Slice := ⟨13112573279, 13115982918, 42696435560, 42708080570, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213103 := by decide +kernel

def plan : Schedule 13112573279 13115982918 42696435560 42708080570 :=
  .leaf slice bounds.1

end Direct300.S3668
