import Direct300.Schedule

namespace Direct300.S1698

def slice : Slice := ⟨6293039111, 6296569502, 19755766983, 19767411993, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 220650 := by decide +kernel

def plan : Schedule 6293039111 6296569502 19755766983 19767411993 :=
  .leaf slice bounds.1

end Direct300.S1698
