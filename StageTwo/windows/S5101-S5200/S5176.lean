import Direct300.Schedule

namespace Direct300.S5176

def slice : Slice := ⟨18212910198, 18216268119, 60256256460, 60267900407, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209871 := by decide +kernel

def plan : Schedule 18212910198 18216268119 60256256460 60267900407 :=
  .leaf slice bounds.1

end Direct300.S5176
