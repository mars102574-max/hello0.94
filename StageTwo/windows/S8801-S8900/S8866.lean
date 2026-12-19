import Direct300.Schedule

namespace Direct300.S8866

def slice : Slice := ⟨30447118906, 30450399461, 103222429767, 103234073714, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205035 := by decide +kernel

def plan : Schedule 30447118906 30450399461 103222429767 103234073714 :=
  .leaf slice bounds.1

end Direct300.S8866
