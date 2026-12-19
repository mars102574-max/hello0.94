import Direct300.Schedule

namespace Direct300.S9168

def slice : Slice := ⟨31437135022, 31440410878, 106738902485, 106750546437, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204741 := by decide +kernel

def plan : Schedule 31437135022 31440410878 106738902485 106750546437 :=
  .leaf slice bounds.1

end Direct300.S9168
