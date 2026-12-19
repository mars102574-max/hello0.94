import Direct300.Schedule

namespace Direct300.S4571

def slice : Slice := ⟨16175924144, 16179300444, 53211667067, 53223311017, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211019 := by decide +kernel

def plan : Schedule 16175924144 16179300444 53211667067 53223311017 :=
  .leaf slice bounds.1

end Direct300.S4571
