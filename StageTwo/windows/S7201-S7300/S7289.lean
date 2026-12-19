import Direct300.Schedule

namespace Direct300.S7289

def slice : Slice := ⟨25252563294, 25255871598, 84859921551, 84871565501, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206769 := by decide +kernel

def plan : Schedule 25252563294 25255871598 84859921551 84871565501 :=
  .leaf slice bounds.1

end Direct300.S7289
