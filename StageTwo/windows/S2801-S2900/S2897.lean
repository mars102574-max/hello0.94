import Direct300.Schedule

namespace Direct300.S2897

def slice : Slice := ⟨10470391703, 10473837469, 33718133289, 33729778299, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215361 := by decide +kernel

def plan : Schedule 10470391703 10473837469 33718133289 33729778299 :=
  .leaf slice bounds.1

end Direct300.S2897
