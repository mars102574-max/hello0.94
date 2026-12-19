import Direct300.Schedule

namespace Direct300.S1800

def slice : Slice := ⟨6652657248, 6656178200, 20943557947, 20955202955, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 220060 := by decide +kernel

def plan : Schedule 6652657248 6656178200 20943557947 20955202955 :=
  .leaf slice bounds.1

end Direct300.S1800
