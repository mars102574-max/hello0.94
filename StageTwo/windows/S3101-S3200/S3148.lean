import Direct300.Schedule

namespace Direct300.S3148

def slice : Slice := ⟨11333653920, 11337086879, 36641030656, 36652675664, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214560 := by decide +kernel

def plan : Schedule 11333653920 11337086879 36641030656 36652675664 :=
  .leaf slice bounds.1

end Direct300.S3148
