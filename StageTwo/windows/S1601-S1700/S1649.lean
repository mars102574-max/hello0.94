import Direct300.Schedule

namespace Direct300.S1649

def slice : Slice := ⟨6119931665, 6123466813, 19185161521, 19196806533, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 220947 := by decide +kernel

def plan : Schedule 6119931665 6123466813 19185161521 19196806533 :=
  .leaf slice bounds.1

end Direct300.S1649
