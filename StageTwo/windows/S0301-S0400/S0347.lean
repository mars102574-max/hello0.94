import Direct300.Schedule

namespace Direct300.S0347

def slice : Slice := ⟨1391077617, 1394890087, 4032847651, 4044507916, 11660265⟩

theorem bounds : slice.Valid ∧ slice.pages = 238280 := by decide +kernel

def plan : Schedule 1391077617 1394890087 4032847651 4044507916 :=
  .leaf slice bounds.1

end Direct300.S0347
