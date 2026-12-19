import Direct300.Schedule

namespace Direct300.S2026

def slice : Slice := ⟨7446210596, 7449712563, 23575330077, 23586975085, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 218873 := by decide +kernel

def plan : Schedule 7446210596 7449712563 23575330077 23586975085 :=
  .leaf slice bounds.1

end Direct300.S2026
