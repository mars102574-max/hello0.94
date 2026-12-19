import Direct300.Schedule

namespace Direct300.S3663

def slice : Slice := ⟨13095524463, 13098934309, 42638210511, 42649855521, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213116 := by decide +kernel

def plan : Schedule 13095524463 13098934309 42638210511 42649855521 :=
  .leaf slice bounds.1

end Direct300.S3663
