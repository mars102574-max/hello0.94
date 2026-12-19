import Direct300.Schedule

namespace Direct300.S6669

def slice : Slice := ⟨23197520732, 23200841782, 77640672923, 77652316871, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207566 := by decide +kernel

def plan : Schedule 23197520732 23200841782 77640672923 77652316871 :=
  .leaf slice bounds.1

end Direct300.S6669
