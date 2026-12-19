import Direct300.Schedule

namespace Direct300.S0059

def slice : Slice := ⟨258217858, 262321168, 679386661, 690840939, 11454278⟩

theorem bounds : slice.Valid ∧ slice.pages = 256457 := by decide +kernel

def plan : Schedule 258217858 262321168 679386661 690840939 :=
  .leaf slice bounds.1

end Direct300.S0059
