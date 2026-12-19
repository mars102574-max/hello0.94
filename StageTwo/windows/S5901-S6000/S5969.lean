import Direct300.Schedule

namespace Direct300.S5969

def slice : Slice := ⟨20867277866, 20870614951, 69489908336, 69501552285, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208568 := by decide +kernel

def plan : Schedule 20867277866 20870614951 69489908336 69501552285 :=
  .leaf slice bounds.1

end Direct300.S5969
