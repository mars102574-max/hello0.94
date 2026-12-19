import Direct300.Schedule

namespace Direct300.S1841

def slice : Slice := ⟨6796943383, 6800460705, 21421003331, 21432648341, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219833 := by decide +kernel

def plan : Schedule 6796943383 6800460705 21421003331 21432648341 :=
  .leaf slice bounds.1

end Direct300.S1841
