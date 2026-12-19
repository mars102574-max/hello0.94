import Direct300.Schedule

namespace Direct300.S2273

def slice : Slice := ⟨8308901683, 8312385377, 26451647406, 26463292416, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217731 := by decide +kernel

def plan : Schedule 8308901683 8312385377 26451647406 26463292416 :=
  .leaf slice bounds.1

end Direct300.S2273
