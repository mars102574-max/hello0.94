import Direct300.Schedule

namespace Direct300.S0435

def slice : Slice := ⟨1724364277, 1728125512, 5058017291, 5069649261, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 235078 := by decide +kernel

def plan : Schedule 1724364277 1728125512 5058017291 5069649261 :=
  .leaf slice bounds.1

end Direct300.S0435
