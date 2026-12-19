import Direct300.Schedule

namespace Direct300.S0648

def slice : Slice := ⟨2517346050, 2521035515, 7535626821, 7547258790, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 230592 := by decide +kernel

def plan : Schedule 2517346050 2521035515 7535626821 7547258790 :=
  .leaf slice bounds.1

end Direct300.S0648
