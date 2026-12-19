import Direct300.Schedule

namespace Direct300.S3814

def slice : Slice := ⟨13609949463, 13613353198, 44396606934, 44408251944, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212734 := by decide +kernel

def plan : Schedule 13609949463 13613353198 44396606934 44408251944 :=
  .leaf slice bounds.1

end Direct300.S3814
