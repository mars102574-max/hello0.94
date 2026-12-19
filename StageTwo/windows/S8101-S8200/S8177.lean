import Direct300.Schedule

namespace Direct300.S8177

def slice : Slice := ⟨28182938520, 28186230481, 95199748626, 95211392574, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205748 := by decide +kernel

def plan : Schedule 28182938520 28186230481 95199748626 95211392574 :=
  .leaf slice bounds.1

end Direct300.S8177
