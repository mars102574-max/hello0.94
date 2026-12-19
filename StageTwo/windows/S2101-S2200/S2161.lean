import Direct300.Schedule

namespace Direct300.S2161

def slice : Slice := ⟨7918279938, 7921771635, 25147406348, 25159051358, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218232 := by decide +kernel

def plan : Schedule 7918279938 7921771635 25147406348 25159051358 :=
  .leaf slice bounds.1

end Direct300.S2161
