import Direct300.Schedule

namespace Direct300.S5483

def slice : Slice := ⟨19242485302, 19245834771, 63830948925, 63842592876, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209342 := by decide +kernel

def plan : Schedule 19242485302 19245834771 63830948925 63842592876 :=
  .leaf slice bounds.1

end Direct300.S5483
