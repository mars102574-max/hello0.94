import Direct300.Schedule

namespace Direct300.S0552

def slice : Slice := ⟨2161812555, 2165530574, 6418957736, 6430589707, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 232377 := by decide +kernel

def plan : Schedule 2161812555 2165530574 6418957736 6430589707 :=
  .leaf slice bounds.1

end Direct300.S0552
