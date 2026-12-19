import Direct300.Schedule

namespace Direct300.S3098

def slice : Slice := ⟨11161943387, 11165378807, 36058780185, 36070425194, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214714 := by decide +kernel

def plan : Schedule 11161943387 11165378807 36058780185 36070425194 :=
  .leaf slice bounds.1

end Direct300.S3098
