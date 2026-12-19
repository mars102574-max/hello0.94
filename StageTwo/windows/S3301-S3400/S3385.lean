import Direct300.Schedule

namespace Direct300.S3385

def slice : Slice := ⟨12145936861, 12149358710, 39400897889, 39412542901, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213866 := by decide +kernel

def plan : Schedule 12145936861 12149358710 39400897889 39412542901 :=
  .leaf slice bounds.1

end Direct300.S3385
