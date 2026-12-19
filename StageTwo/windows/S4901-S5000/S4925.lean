import Direct300.Schedule

namespace Direct300.S4925

def slice : Slice := ⟨17369157083, 17372522330, 57333625158, 57345269106, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210328 := by decide +kernel

def plan : Schedule 17369157083 17372522330 57333625158 57345269106 :=
  .leaf slice bounds.1

end Direct300.S4925
