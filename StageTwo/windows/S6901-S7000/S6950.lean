import Direct300.Schedule

namespace Direct300.S6950

def slice : Slice := ⟨24129899439, 24133214559, 80912622706, 80924266654, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207195 := by decide +kernel

def plan : Schedule 24129899439 24133214559 80912622706 80924266654 :=
  .leaf slice bounds.1

end Direct300.S6950
