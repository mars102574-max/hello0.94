import Direct300.Schedule

namespace Direct300.S0476

def slice : Slice := ⟨1878240269, 1881985048, 5534928047, 5546560015, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 234049 := by decide +kernel

def plan : Schedule 1878240269 1881985048 5534928047 5546560015 :=
  .leaf slice bounds.1

end Direct300.S0476
