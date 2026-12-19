import Direct300.Schedule

namespace Direct300.S2025

def slice : Slice := ⟨7442708550, 7446210596, 23563685067, 23575330077, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218878 := by decide +kernel

def plan : Schedule 7442708550 7446210596 23563685067 23575330077 :=
  .leaf slice bounds.1

end Direct300.S2025
