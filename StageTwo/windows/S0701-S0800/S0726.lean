import Direct300.Schedule

namespace Direct300.S0726

def slice : Slice := ⟨2804338810, 2808008291, 8442920451, 8454552422, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 229343 := by decide +kernel

def plan : Schedule 2804338810 2808008291 8442920451 8454552422 :=
  .leaf slice bounds.1

end Direct300.S0726
