import Direct300.Schedule

namespace Direct300.S6308

def slice : Slice := ⟨21997183077, 22000512155, 73437207187, 73448851134, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208068 := by decide +kernel

def plan : Schedule 21997183077 22000512155 73437207187 73448851134 :=
  .leaf slice bounds.1

end Direct300.S6308
