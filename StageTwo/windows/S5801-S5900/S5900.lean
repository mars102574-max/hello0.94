import Direct300.Schedule

namespace Direct300.S5900

def slice : Slice := ⟨20636959955, 20640298731, 68686475827, 68698119780, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 208674 := by decide +kernel

def plan : Schedule 20636959955 20640298731 68686475827 68698119780 :=
  .leaf slice bounds.1

end Direct300.S5900
