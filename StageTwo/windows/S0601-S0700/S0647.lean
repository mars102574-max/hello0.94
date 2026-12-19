import Direct300.Schedule

namespace Direct300.S0647

def slice : Slice := ⟨2513656312, 2517346050, 7523994852, 7535626821, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 230609 := by decide +kernel

def plan : Schedule 2513656312 2517346050 7523994852 7535626821 :=
  .leaf slice bounds.1

end Direct300.S0647
