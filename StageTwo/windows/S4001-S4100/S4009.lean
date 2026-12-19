import Direct300.Schedule

namespace Direct300.S4009

def slice : Slice := ⟨14272942268, 14276338489, 46667383773, 46679028783, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212264 := by decide +kernel

def plan : Schedule 14272942268 14276338489 46667383773 46679028783 :=
  .leaf slice bounds.1

end Direct300.S4009
