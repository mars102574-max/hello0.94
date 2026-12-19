import Direct300.Schedule

namespace Direct300.S7957

def slice : Slice := ⟨27458282247, 27461578071, 92638079756, 92649723703, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205989 := by decide +kernel

def plan : Schedule 27458282247 27461578071 92638079756 92649723703 :=
  .leaf slice bounds.1

end Direct300.S7957
