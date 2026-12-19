import Direct300.Schedule

namespace Direct300.S4485

def slice : Slice := ⟨15885439894, 15888819019, 52210287420, 52221931369, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211196 := by decide +kernel

def plan : Schedule 15885439894 15888819019 52210287420 52221931369 :=
  .leaf slice bounds.1

end Direct300.S4485
