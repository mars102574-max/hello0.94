import Direct300.Schedule

namespace Direct300.S5233

def slice : Slice := ⟨18404266560, 18407622872, 60919961573, 60931605524, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209770 := by decide +kernel

def plan : Schedule 18404266560 18407622872 60919961573 60931605524 :=
  .leaf slice bounds.1

end Direct300.S5233
