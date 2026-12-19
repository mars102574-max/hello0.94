import Direct300.Schedule

namespace Direct300.S5970

def slice : Slice := ⟨20870614951, 20873952012, 69501552285, 69513196235, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208567 := by decide +kernel

def plan : Schedule 20870614951 20873952012 69501552285 69513196235 :=
  .leaf slice bounds.1

end Direct300.S5970
