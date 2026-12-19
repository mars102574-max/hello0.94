import Direct300.Schedule

namespace Direct300.S3056

def slice : Slice := ⟨11017610707, 11021048227, 35569689787, 35581334796, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214845 := by decide +kernel

def plan : Schedule 11017610707 11021048227 35569689787 35581334796 :=
  .leaf slice bounds.1

end Direct300.S3056
