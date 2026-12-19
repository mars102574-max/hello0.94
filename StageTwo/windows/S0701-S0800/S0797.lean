import Direct300.Schedule

namespace Direct300.S0797

def slice : Slice := ⟨3064293418, 3067946649, 9268790294, 9280422262, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 228327 := by decide +kernel

def plan : Schedule 3064293418 3067946649 9268790294 9280422262 :=
  .leaf slice bounds.1

end Direct300.S0797
