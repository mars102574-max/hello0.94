import Direct300.Schedule

namespace Direct300.S5875

def slice : Slice := ⟨20553482549, 20556821942, 68395377093, 68407021041, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208713 := by decide +kernel

def plan : Schedule 20553482549 20556821942 68395377093 68407021041 :=
  .leaf slice bounds.1

end Direct300.S5875
