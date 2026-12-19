import Direct300.Schedule

namespace Direct300.S8895

def slice : Slice := ⟨30542248588, 30545528685, 103560104299, 103571748250, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205007 := by decide +kernel

def plan : Schedule 30542248588 30545528685 103560104299 103571748250 :=
  .leaf slice bounds.1

end Direct300.S8895
