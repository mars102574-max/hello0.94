import Direct300.Schedule

namespace Direct300.S5044

def slice : Slice := ⟨17769412798, 17772774523, 58719255138, 58730899088, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210108 := by decide +kernel

def plan : Schedule 17769412798 17772774523 58719255138 58730899088 :=
  .leaf slice bounds.1

end Direct300.S5044
