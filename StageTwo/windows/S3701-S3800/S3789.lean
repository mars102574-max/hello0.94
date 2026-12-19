import Direct300.Schedule

namespace Direct300.S3789

def slice : Slice := ⟨13524843197, 13528247925, 44105481698, 44117126708, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212796 := by decide +kernel

def plan : Schedule 13524843197 13528247925 44105481698 44117126708 :=
  .leaf slice bounds.1

end Direct300.S3789
