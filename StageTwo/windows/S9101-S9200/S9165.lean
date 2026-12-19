import Direct300.Schedule

namespace Direct300.S9165

def slice : Slice := ⟨31427307364, 31430583265, 106703970638, 106715614586, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204744 := by decide +kernel

def plan : Schedule 31427307364 31430583265 106703970638 106715614586 :=
  .leaf slice bounds.1

end Direct300.S9165
