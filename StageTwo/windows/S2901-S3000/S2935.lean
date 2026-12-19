import Direct300.Schedule

namespace Direct300.S2935

def slice : Slice := ⟨10601293442, 10604737193, 34160643647, 34172288656, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215235 := by decide +kernel

def plan : Schedule 10601293442 10604737193 34160643647 34172288656 :=
  .leaf slice bounds.1

end Direct300.S2935
