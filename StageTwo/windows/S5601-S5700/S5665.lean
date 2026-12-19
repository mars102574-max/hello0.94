import Direct300.Schedule

namespace Direct300.S5665

def slice : Slice := ⟨19851654161, 19854998857, 65950147720, 65961791666, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 209044 := by decide +kernel

def plan : Schedule 19851654161 19854998857 65950147720 65961791666 :=
  .leaf slice bounds.1

end Direct300.S5665
