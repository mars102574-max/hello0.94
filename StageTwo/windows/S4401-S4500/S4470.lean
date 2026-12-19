import Direct300.Schedule

namespace Direct300.S4470

def slice : Slice := ⟨15834749030, 15838128654, 52035628180, 52047272129, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211227 := by decide +kernel

def plan : Schedule 15834749030 15838128654 52035628180 52047272129 :=
  .leaf slice bounds.1

end Direct300.S4470
