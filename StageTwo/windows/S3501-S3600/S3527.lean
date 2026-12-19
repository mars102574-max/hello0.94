import Direct300.Schedule

namespace Direct300.S3527

def slice : Slice := ⟨12631394714, 12634810303, 41054489229, 41066134238, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213475 := by decide +kernel

def plan : Schedule 12631394714 12634810303 41054489229 41066134238 :=
  .leaf slice bounds.1

end Direct300.S3527
