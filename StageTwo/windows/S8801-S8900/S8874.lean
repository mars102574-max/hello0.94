import Direct300.Schedule

namespace Direct300.S8874

def slice : Slice := ⟨30473362906, 30476643335, 103315581361, 103327225311, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205027 := by decide +kernel

def plan : Schedule 30473362906 30476643335 103315581361 103327225311 :=
  .leaf slice bounds.1

end Direct300.S8874
