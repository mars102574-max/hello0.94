import Direct300.Schedule

namespace Direct300.S0856

def slice : Slice := ⟨3279471374, 3283112262, 9955076502, 9966708472, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 227556 := by decide +kernel

def plan : Schedule 3279471374 3283112262 9955076502 9966708472 :=
  .leaf slice bounds.1

end Direct300.S0856
