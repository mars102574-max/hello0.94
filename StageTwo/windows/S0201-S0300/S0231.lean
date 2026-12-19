import Direct300.Schedule

namespace Direct300.S0231

def slice : Slice := ⟨944591923, 948482624, 2680256760, 2691917028, 11660268⟩

theorem bounds : slice.Valid ∧ slice.pages = 243169 := by decide +kernel

def plan : Schedule 944591923 948482624 2680256760 2691917028 :=
  .leaf slice bounds.1

end Direct300.S0231
