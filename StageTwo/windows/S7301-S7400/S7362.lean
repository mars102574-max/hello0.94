import Direct300.Schedule

namespace Direct300.S7362

def slice : Slice := ⟨25494018147, 25497325028, 85709929858, 85721573809, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206681 := by decide +kernel

def plan : Schedule 25494018147 25497325028 85709929858 85721573809 :=
  .leaf slice bounds.1

end Direct300.S7362
