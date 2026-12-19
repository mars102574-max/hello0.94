import Direct300.Schedule

namespace Direct300.S1061

def slice : Slice := ⟨4021971085, 4025575347, 12339630274, 12351262243, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 225267 := by decide +kernel

def plan : Schedule 4021971085 4025575347 12339630274 12351262243 :=
  .leaf slice bounds.1

end Direct300.S1061
