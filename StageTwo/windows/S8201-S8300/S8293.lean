import Direct300.Schedule

namespace Direct300.S8293

def slice : Slice := ⟨28564691239, 28567981209, 96550446757, 96562090707, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205624 := by decide +kernel

def plan : Schedule 28564691239 28567981209 96550446757 96562090707 :=
  .leaf slice bounds.1

end Direct300.S8293
