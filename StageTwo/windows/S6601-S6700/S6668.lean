import Direct300.Schedule

namespace Direct300.S6668

def slice : Slice := ⟨23194199660, 23197520732, 77629028971, 77640672923, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207567 := by decide +kernel

def plan : Schedule 23194199660 23197520732 77629028971 77640672923 :=
  .leaf slice bounds.1

end Direct300.S6668
