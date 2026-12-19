import Direct300.Schedule

namespace Direct300.S6896

def slice : Slice := ⟨23950852203, 23954168442, 80283849436, 80295493384, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207265 := by decide +kernel

def plan : Schedule 23950852203 23954168442 80283849436 80295493384 :=
  .leaf slice bounds.1

end Direct300.S6896
