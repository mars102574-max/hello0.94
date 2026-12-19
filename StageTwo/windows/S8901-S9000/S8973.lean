import Direct300.Schedule

namespace Direct300.S8973

def slice : Slice := ⟨30798048853, 30801327724, 104468332350, 104479976302, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204930 := by decide +kernel

def plan : Schedule 30798048853 30801327724 104468332350 104479976302 :=
  .leaf slice bounds.1

end Direct300.S8973
