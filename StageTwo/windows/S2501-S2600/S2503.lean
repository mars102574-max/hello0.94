import Direct300.Schedule

namespace Direct300.S2503

def slice : Slice := ⟨9108383868, 9111852393, 29129999575, 29141644585, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216783 := by decide +kernel

def plan : Schedule 9108383868 9111852393 29129999575 29141644585 :=
  .leaf slice bounds.1

end Direct300.S2503
