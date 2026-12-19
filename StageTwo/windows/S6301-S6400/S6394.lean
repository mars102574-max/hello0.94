import Direct300.Schedule

namespace Direct300.S6394

def slice : Slice := ⟨22283400454, 22286727575, 74438586835, 74450230782, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207946 := by decide +kernel

def plan : Schedule 22283400454 22286727575 74438586835 74450230782 :=
  .leaf slice bounds.1

end Direct300.S6394
