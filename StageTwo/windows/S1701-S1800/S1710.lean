import Direct300.Schedule

namespace Direct300.S1710

def slice : Slice := ⟨6335397513, 6338926762, 19895507099, 19907152108, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220579 := by decide +kernel

def plan : Schedule 6335397513 6338926762 19895507099 19907152108 :=
  .leaf slice bounds.1

end Direct300.S1710
