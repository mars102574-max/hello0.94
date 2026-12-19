import Direct300.Schedule

namespace Direct300.S0116

def slice : Slice := ⟨490368423, 494394953, 1340242851, 1351891366, 11648515⟩

theorem bounds : slice.Valid ∧ slice.pages = 251659 := by decide +kernel

def plan : Schedule 490368423 494394953 1340242851 1351891366 :=
  .leaf slice bounds.1

end Direct300.S0116
