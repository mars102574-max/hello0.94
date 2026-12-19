import Direct300.Schedule

namespace Direct300.S2146

def slice : Slice := ⟨7865895646, 7869388449, 24972731209, 24984376218, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218301 := by decide +kernel

def plan : Schedule 7865895646 7869388449 24972731209 24984376218 :=
  .leaf slice bounds.1

end Direct300.S2146
