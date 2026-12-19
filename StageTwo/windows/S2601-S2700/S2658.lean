import Direct300.Schedule

namespace Direct300.S2658

def slice : Slice := ⟨9645274294, 9648733429, 30934976036, 30946621045, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216196 := by decide +kernel

def plan : Schedule 9645274294 9648733429 30934976036 30946621045 :=
  .leaf slice bounds.1

end Direct300.S2658
