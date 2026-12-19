import Direct300.Schedule

namespace Direct300.S8213

def slice : Slice := ⟨28301438251, 28304729591, 95618930805, 95630574755, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205709 := by decide +kernel

def plan : Schedule 28301438251 28304729591 95618930805 95630574755 :=
  .leaf slice bounds.1

end Direct300.S8213
