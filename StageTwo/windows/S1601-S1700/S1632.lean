import Direct300.Schedule

namespace Direct300.S1632

def slice : Slice := ⟨6059819011, 6063355845, 18987196362, 18998841373, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 221053 := by decide +kernel

def plan : Schedule 6059819011 6063355845 18987196362 18998841373 :=
  .leaf slice bounds.1

end Direct300.S1632
