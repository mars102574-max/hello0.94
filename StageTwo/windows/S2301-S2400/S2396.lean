import Direct300.Schedule

namespace Direct300.S2396

def slice : Slice := ⟨8736884211, 8740359596, 27883983564, 27895628577, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 217212 := by decide +kernel

def plan : Schedule 8736884211 8740359596 27883983564 27895628577 :=
  .leaf slice bounds.1

end Direct300.S2396
