import Direct300.Schedule

namespace Direct300.S1406

def slice : Slice := ⟨5257796436, 5261357700, 16355424233, 16367069240, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 222579 := by decide +kernel

def plan : Schedule 5257796436 5261357700 16355424233 16367069240 :=
  .leaf slice bounds.1

end Direct300.S1406
