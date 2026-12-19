import Direct300.Schedule

namespace Direct300.S8584

def slice : Slice := ⟨29521362446, 29524647549, 99938836035, 99950479982, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205319 := by decide +kernel

def plan : Schedule 29521362446 29524647549 99938836035 99950479982 :=
  .leaf slice bounds.1

end Direct300.S8584
