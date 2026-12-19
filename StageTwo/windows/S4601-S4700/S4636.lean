import Direct300.Schedule

namespace Direct300.S4636

def slice : Slice := ⟨16395316318, 16398690519, 53968523781, 53980167727, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 210888 := by decide +kernel

def plan : Schedule 16395316318 16398690519 53968523781 53980167727 :=
  .leaf slice bounds.1

end Direct300.S4636
