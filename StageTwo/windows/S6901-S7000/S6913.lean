import Direct300.Schedule

namespace Direct300.S6913

def slice : Slice := ⟨24007225447, 24010541333, 80481796577, 80493440526, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207243 := by decide +kernel

def plan : Schedule 24007225447 24010541333 80481796577 80493440526 :=
  .leaf slice bounds.1

end Direct300.S6913
