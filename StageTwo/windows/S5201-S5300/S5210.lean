import Direct300.Schedule

namespace Direct300.S5210

def slice : Slice := ⟨18327063630, 18330420589, 60652150738, 60663794689, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209810 := by decide +kernel

def plan : Schedule 18327063630 18330420589 60652150738 60663794689 :=
  .leaf slice bounds.1

end Direct300.S5210
