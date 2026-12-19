import Direct300.Schedule

namespace Direct300.S6395

def slice : Slice := ⟨22286727575, 22290054674, 74450230782, 74461874732, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207944 := by decide +kernel

def plan : Schedule 22286727575 22290054674 74450230782 74461874732 :=
  .leaf slice bounds.1

end Direct300.S6395
