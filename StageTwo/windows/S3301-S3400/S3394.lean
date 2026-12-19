import Direct300.Schedule

namespace Direct300.S3394

def slice : Slice := ⟨12176731874, 12180153317, 39505702976, 39517347985, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213841 := by decide +kernel

def plan : Schedule 12176731874 12180153317 39505702976 39517347985 :=
  .leaf slice bounds.1

end Direct300.S3394
