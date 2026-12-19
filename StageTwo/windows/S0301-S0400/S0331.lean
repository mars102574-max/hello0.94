import Direct300.Schedule

namespace Direct300.S0331

def slice : Slice := ⟨1330002932, 1333824317, 3846283388, 3857943654, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 238837 := by decide +kernel

def plan : Schedule 1330002932 1333824317 3846283388 3857943654 :=
  .leaf slice bounds.1

end Direct300.S0331
