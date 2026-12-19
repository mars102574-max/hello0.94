import Direct300.Schedule

namespace Direct300.S6373

def slice : Slice := ⟨22213525677, 22216853274, 74194063897, 74205707847, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207975 := by decide +kernel

def plan : Schedule 22213525677 22216853274 74194063897 74205707847 :=
  .leaf slice bounds.1

end Direct300.S6373
