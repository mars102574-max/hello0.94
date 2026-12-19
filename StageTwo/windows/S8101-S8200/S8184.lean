import Direct300.Schedule

namespace Direct300.S8184

def slice : Slice := ⟨28205981887, 28209273727, 95281256271, 95292900219, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205740 := by decide +kernel

def plan : Schedule 28205981887 28209273727 95281256271 95292900219 :=
  .leaf slice bounds.1

end Direct300.S8184
