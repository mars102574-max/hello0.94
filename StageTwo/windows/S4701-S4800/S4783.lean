import Direct300.Schedule

namespace Direct300.S4783

def slice : Slice := ⟨16890984232, 16894353806, 55680184341, 55691828292, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210599 := by decide +kernel

def plan : Schedule 16890984232 16894353806 55680184341 55691828292 :=
  .leaf slice bounds.1

end Direct300.S4783
