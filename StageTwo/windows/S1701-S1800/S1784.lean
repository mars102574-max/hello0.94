import Direct300.Schedule

namespace Direct300.S1784

def slice : Slice := ⟨6596309774, 6599832168, 20757237796, 20768882806, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 220150 := by decide +kernel

def plan : Schedule 6596309774 6599832168 20757237796 20768882806 :=
  .leaf slice bounds.1

end Direct300.S1784
