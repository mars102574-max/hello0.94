import Direct300.Schedule

namespace Direct300.S2895

def slice : Slice := ⟨10463500011, 10466945884, 33694843269, 33706488280, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215368 := by decide +kernel

def plan : Schedule 10463500011 10466945884 33694843269 33706488280 :=
  .leaf slice bounds.1

end Direct300.S2895
