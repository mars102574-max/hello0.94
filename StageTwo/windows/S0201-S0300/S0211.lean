import Direct300.Schedule

namespace Direct300.S0211

def slice : Slice := ⟨866593467, 870502016, 2447051434, 2458711702, 11660268⟩

theorem bounds : slice.Valid ∧ slice.pages = 244285 := by decide +kernel

def plan : Schedule 866593467 870502016 2447051434 2458711702 :=
  .leaf slice bounds.1

end Direct300.S0211
