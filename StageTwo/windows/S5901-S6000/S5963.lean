import Direct300.Schedule

namespace Direct300.S5963

def slice : Slice := ⟨20847254843, 20850592075, 69420044640, 69431688591, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208577 := by decide +kernel

def plan : Schedule 20847254843 20850592075 69420044640 69431688591 :=
  .leaf slice bounds.1

end Direct300.S5963
