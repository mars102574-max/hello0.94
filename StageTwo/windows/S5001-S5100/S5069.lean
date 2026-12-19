import Direct300.Schedule

namespace Direct300.S5069

def slice : Slice := ⟨17853447170, 17856808167, 59010353872, 59021997823, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210063 := by decide +kernel

def plan : Schedule 17853447170 17856808167 59010353872 59021997823 :=
  .leaf slice bounds.1

end Direct300.S5069
