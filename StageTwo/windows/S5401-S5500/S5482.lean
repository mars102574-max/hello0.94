import Direct300.Schedule

namespace Direct300.S5482

def slice : Slice := ⟨19239135807, 19242485302, 63819304977, 63830948925, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209344 := by decide +kernel

def plan : Schedule 19239135807 19242485302 63819304977 63830948925 :=
  .leaf slice bounds.1

end Direct300.S5482
