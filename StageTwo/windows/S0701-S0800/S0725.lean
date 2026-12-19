import Direct300.Schedule

namespace Direct300.S0725

def slice : Slice := ⟨2800669088, 2804338810, 8431288481, 8442920451, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 229358 := by decide +kernel

def plan : Schedule 2800669088 2804338810 8431288481 8442920451 :=
  .leaf slice bounds.1

end Direct300.S0725
