import Direct300.Schedule

namespace Direct300.S0475

def slice : Slice := ⟨1874495106, 1878240269, 5523296076, 5534928047, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 234073 := by decide +kernel

def plan : Schedule 1874495106 1878240269 5523296076 5534928047 :=
  .leaf slice bounds.1

end Direct300.S0475
