import Direct300.Schedule

namespace Direct300.S7331

def slice : Slice := ⟨25391495211, 25394802695, 85348967426, 85360611379, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 206718 := by decide +kernel

def plan : Schedule 25391495211 25394802695 85348967426 85360611379 :=
  .leaf slice bounds.1

end Direct300.S7331
