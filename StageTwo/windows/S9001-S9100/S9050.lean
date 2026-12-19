import Direct300.Schedule

namespace Direct300.S9050

def slice : Slice := ⟨31050476262, 31053753934, 105364916457, 105376560407, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204855 := by decide +kernel

def plan : Schedule 31050476262 31053753934 105364916457 105376560407 :=
  .leaf slice bounds.1

end Direct300.S9050
