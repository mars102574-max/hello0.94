import Direct300.Schedule

namespace Direct300.S8885

def slice : Slice := ⟨30509446752, 30512727007, 103443664804, 103455308755, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205016 := by decide +kernel

def plan : Schedule 30509446752 30512727007 103443664804 103455308755 :=
  .leaf slice bounds.1

end Direct300.S8885
