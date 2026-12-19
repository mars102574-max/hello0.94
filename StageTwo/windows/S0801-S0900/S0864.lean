import Direct300.Schedule

namespace Direct300.S0864

def slice : Slice := ⟨3308592859, 3312232145, 10048132257, 10059764226, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 227456 := by decide +kernel

def plan : Schedule 3308592859 3312232145 10048132257 10059764226 :=
  .leaf slice bounds.1

end Direct300.S0864
