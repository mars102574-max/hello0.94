import Direct300.Schedule

namespace Direct300.S0251

def slice : Slice := ⟨1022249354, 1026123832, 2913462086, 2925122354, 11660268⟩

theorem bounds : slice.Valid ∧ slice.pages = 242155 := by decide +kernel

def plan : Schedule 1022249354 1026123832 2913462086 2925122354 :=
  .leaf slice bounds.1

end Direct300.S0251
