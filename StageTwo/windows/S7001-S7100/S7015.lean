import Direct300.Schedule

namespace Direct300.S7015

def slice : Slice := ⟨24345339487, 24348653273, 81669479417, 81681123367, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207112 := by decide +kernel

def plan : Schedule 24345339487 24348653273 81669479417 81681123367 :=
  .leaf slice bounds.1

end Direct300.S7015
