import Direct300.Schedule

namespace Direct300.S0962

def slice : Slice := ⟨3664332728, 3667953611, 11188065282, 11199697251, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 226306 := by decide +kernel

def plan : Schedule 3664332728 3667953611 11188065282 11199697251 :=
  .leaf slice bounds.1

end Direct300.S0962
