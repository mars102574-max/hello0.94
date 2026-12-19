import Direct300.Schedule

namespace Direct300.S0464

def slice : Slice := ⟨1833272812, 1837022242, 5395344413, 5406976381, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 234340 := by decide +kernel

def plan : Schedule 1833272812 1837022242 5395344413 5406976381 :=
  .leaf slice bounds.1

end Direct300.S0464
