import Direct300.Schedule

namespace Direct300.S8292

def slice : Slice := ⟨28561401252, 28564691239, 96538802806, 96550446757, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205625 := by decide +kernel

def plan : Schedule 28561401252 28564691239 96538802806 96550446757 :=
  .leaf slice bounds.1

end Direct300.S8292
