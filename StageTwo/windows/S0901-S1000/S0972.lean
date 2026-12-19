import Direct300.Schedule

namespace Direct300.S0972

def slice : Slice := ⟨3700533615, 3704152736, 11304384978, 11316016947, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 226196 := by decide +kernel

def plan : Schedule 3700533615 3704152736 11304384978 11316016947 :=
  .leaf slice bounds.1

end Direct300.S0972
