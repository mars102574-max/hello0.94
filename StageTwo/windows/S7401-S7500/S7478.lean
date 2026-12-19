import Direct300.Schedule

namespace Direct300.S7478

def slice : Slice := ⟨25877487737, 25880792388, 87060627990, 87072271941, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206541 := by decide +kernel

def plan : Schedule 25877487737 25880792388 87060627990 87072271941 :=
  .leaf slice bounds.1

end Direct300.S7478
