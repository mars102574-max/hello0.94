import Direct300.Schedule

namespace Direct300.S6947

def slice : Slice := ⟨24119953953, 24123269136, 80877690854, 80889334806, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207199 := by decide +kernel

def plan : Schedule 24119953953 24123269136 80877690854 80889334806 :=
  .leaf slice bounds.1

end Direct300.S6947
