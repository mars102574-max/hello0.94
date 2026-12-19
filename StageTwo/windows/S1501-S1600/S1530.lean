import Direct300.Schedule

namespace Direct300.S1530

def slice : Slice := ⟨5698525593, 5702072965, 17799405399, 17811050411, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 221711 := by decide +kernel

def plan : Schedule 5698525593 5702072965 17799405399 17811050411 :=
  .leaf slice bounds.1

end Direct300.S1530
