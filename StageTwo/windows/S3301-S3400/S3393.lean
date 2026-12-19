import Direct300.Schedule

namespace Direct300.S3393

def slice : Slice := ⟨12173310386, 12176731874, 39494057966, 39505702976, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213843 := by decide +kernel

def plan : Schedule 12173310386 12176731874 39494057966 39505702976 :=
  .leaf slice bounds.1

end Direct300.S3393
