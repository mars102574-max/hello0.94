import Direct300.Schedule

namespace Direct300.S1744

def slice : Slice := ⟨6455339164, 6458865224, 20291437418, 20303082427, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220379 := by decide +kernel

def plan : Schedule 6455339164 6458865224 20291437418 20303082427 :=
  .leaf slice bounds.1

end Direct300.S1744
