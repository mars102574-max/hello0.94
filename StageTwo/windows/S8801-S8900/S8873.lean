import Direct300.Schedule

namespace Direct300.S8873

def slice : Slice := ⟨30470082461, 30473362906, 103303937410, 103315581361, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205028 := by decide +kernel

def plan : Schedule 30470082461 30473362906 103303937410 103315581361 :=
  .leaf slice bounds.1

end Direct300.S8873
