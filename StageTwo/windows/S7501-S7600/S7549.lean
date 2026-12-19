import Direct300.Schedule

namespace Direct300.S7549

def slice : Slice := ⟨26112070746, 26115374051, 87887348397, 87898992348, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206457 := by decide +kernel

def plan : Schedule 26112070746 26115374051 87887348397 87898992348 :=
  .leaf slice bounds.1

end Direct300.S7549
