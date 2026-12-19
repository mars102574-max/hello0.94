import Direct300.Schedule

namespace Direct300.S0247

def slice : Slice := ⟨1006743640, 1010621245, 2866821022, 2878481285, 11660263⟩

theorem bounds : slice.Valid ∧ slice.pages = 242351 := by decide +kernel

def plan : Schedule 1006743640 1010621245 2866821022 2878481285 :=
  .leaf slice bounds.1

end Direct300.S0247
