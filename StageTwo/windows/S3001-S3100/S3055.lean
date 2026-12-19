import Direct300.Schedule

namespace Direct300.S3055

def slice : Slice := ⟨11014173137, 11017610707, 35558044779, 35569689787, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214849 := by decide +kernel

def plan : Schedule 11014173137 11017610707 35558044779 35569689787 :=
  .leaf slice bounds.1

end Direct300.S3055
