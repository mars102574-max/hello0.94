import Direct300.Schedule

namespace Direct300.S0095

def slice : Slice := ⟨404179380, 408356357, 1092242284, 1104198231, 11955947⟩

theorem bounds : slice.Valid ∧ slice.pages = 261062 := by decide +kernel

def plan : Schedule 404179380 408356357 1092242284 1104198231 :=
  .leaf slice bounds.1

end Direct300.S0095
