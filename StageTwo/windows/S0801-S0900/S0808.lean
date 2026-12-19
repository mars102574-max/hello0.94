import Direct300.Schedule

namespace Direct300.S0808

def slice : Slice := ⟨3104467053, 3108117909, 9396741962, 9408373930, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 228179 := by decide +kernel

def plan : Schedule 3104467053 3108117909 9396741962 9408373930 :=
  .leaf slice bounds.1

end Direct300.S0808
