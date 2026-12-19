import Direct300.Schedule

namespace Direct300.S9332

def slice : Slice := ⟨31974172346, 31977445719, 108648510188, 108660154139, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204586 := by decide +kernel

def plan : Schedule 31974172346 31977445719 108648510188 108660154139 :=
  .leaf slice bounds.1

end Direct300.S9332
