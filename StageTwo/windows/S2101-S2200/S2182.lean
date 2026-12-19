import Direct300.Schedule

namespace Direct300.S2182

def slice : Slice := ⟨7991590200, 7995080362, 25391951549, 25403596558, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218136 := by decide +kernel

def plan : Schedule 7991590200 7995080362 25391951549 25403596558 :=
  .leaf slice bounds.1

end Direct300.S2182
