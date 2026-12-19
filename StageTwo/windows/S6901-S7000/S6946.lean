import Direct300.Schedule

namespace Direct300.S6946

def slice : Slice := ⟨24116638750, 24119953953, 80866046906, 80877690854, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207201 := by decide +kernel

def plan : Schedule 24116638750 24119953953 80866046906 80877690854 :=
  .leaf slice bounds.1

end Direct300.S6946
