import Direct300.Schedule

namespace Direct300.S0827

def slice : Slice := ⟨3173796963, 3177443798, 9617749383, 9629381354, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 227928 := by decide +kernel

def plan : Schedule 3173796963 3177443798 9617749383 9629381354 :=
  .leaf slice bounds.1

end Direct300.S0827
