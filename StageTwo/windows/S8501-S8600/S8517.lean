import Direct300.Schedule

namespace Direct300.S8517

def slice : Slice := ⟨29301223008, 29304509216, 99158691423, 99170335372, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205388 := by decide +kernel

def plan : Schedule 29301223008 29304509216 99158691423 99170335372 :=
  .leaf slice bounds.1

end Direct300.S8517
