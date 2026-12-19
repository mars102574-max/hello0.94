import Direct300.Schedule

namespace Direct300.S1534

def slice : Slice := ⟨5712714437, 5716261381, 17845985438, 17857630448, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 221684 := by decide +kernel

def plan : Schedule 5712714437 5716261381 17845985438 17857630448 :=
  .leaf slice bounds.1

end Direct300.S1534
