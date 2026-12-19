import Direct300.Schedule

namespace Direct300.S0973

def slice : Slice := ⟨3704152736, 3707771682, 11316016947, 11327648915, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 226185 := by decide +kernel

def plan : Schedule 3704152736 3707771682 11316016947 11327648915 :=
  .leaf slice bounds.1

end Direct300.S0973
