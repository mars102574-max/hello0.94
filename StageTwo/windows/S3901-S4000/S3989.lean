import Direct300.Schedule

namespace Direct300.S3989

def slice : Slice := ⟨14205009960, 14208406933, 46434483585, 46446128595, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212311 := by decide +kernel

def plan : Schedule 14205009960 14208406933 46434483585 46446128595 :=
  .leaf slice bounds.1

end Direct300.S3989
