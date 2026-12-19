import Direct300.Schedule

namespace Direct300.S3369

def slice : Slice := ⟨12091181149, 12094603720, 39214577740, 39226222748, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 213911 := by decide +kernel

def plan : Schedule 12091181149 12094603720 39214577740 39226222748 :=
  .leaf slice bounds.1

end Direct300.S3369
