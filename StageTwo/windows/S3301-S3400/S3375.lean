import Direct300.Schedule

namespace Direct300.S3375

def slice : Slice := ⟨12111715897, 12115138197, 39284447795, 39296092805, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213894 := by decide +kernel

def plan : Schedule 12111715897 12115138197 39284447795 39296092805 :=
  .leaf slice bounds.1

end Direct300.S3375
