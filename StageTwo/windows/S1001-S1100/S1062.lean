import Direct300.Schedule

namespace Direct300.S1062

def slice : Slice := ⟨4025575347, 4029179450, 12351262243, 12362894212, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 225257 := by decide +kernel

def plan : Schedule 4025575347 4029179450 12351262243 12362894212 :=
  .leaf slice bounds.1

end Direct300.S1062
