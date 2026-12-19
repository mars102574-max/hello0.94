import Direct300.Schedule

namespace Direct300.S4894

def slice : Slice := ⟨17264819502, 17268185682, 56972662725, 56984306674, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210387 := by decide +kernel

def plan : Schedule 17264819502 17268185682 56972662725 56984306674 :=
  .leaf slice bounds.1

end Direct300.S4894
