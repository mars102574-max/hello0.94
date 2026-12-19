import Direct300.Schedule

namespace Direct300.S1679

def slice : Slice := ⟨6225943456, 6229475673, 19534511806, 19546156816, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 220764 := by decide +kernel

def plan : Schedule 6225943456 6229475673 19534511806 19546156816 :=
  .leaf slice bounds.1

end Direct300.S1679
