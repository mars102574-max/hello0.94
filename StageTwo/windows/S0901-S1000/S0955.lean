import Direct300.Schedule

namespace Direct300.S0955

def slice : Slice := ⟨3638981571, 3642603699, 11106641495, 11118273463, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 226383 := by decide +kernel

def plan : Schedule 3638981571 3642603699 11106641495 11118273463 :=
  .leaf slice bounds.1

end Direct300.S0955
