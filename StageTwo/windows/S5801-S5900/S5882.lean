import Direct300.Schedule

namespace Direct300.S5882

def slice : Slice := ⟨20576857780, 20580197000, 68476884739, 68488528689, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208702 := by decide +kernel

def plan : Schedule 20576857780 20580197000 68476884739 68488528689 :=
  .leaf slice bounds.1

end Direct300.S5882
