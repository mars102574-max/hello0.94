import Direct300.Schedule

namespace Direct300.S4350

def slice : Slice := ⟨15428943418, 15432327407, 50638331990, 50649976998, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211500 := by decide +kernel

def plan : Schedule 15428943418 15432327407 50638331990 50649976998 :=
  .leaf slice bounds.1

end Direct300.S4350
