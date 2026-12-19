import Direct300.Schedule

namespace Direct300.S4913

def slice : Slice := ⟨17328771772, 17332137380, 57193897766, 57205541716, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210351 := by decide +kernel

def plan : Schedule 17328771772 17332137380 57193897766 57205541716 :=
  .leaf slice bounds.1

end Direct300.S4913
