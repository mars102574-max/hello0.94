import Direct300.Schedule

namespace Direct300.S0826

def slice : Slice := ⟨3170149919, 3173796963, 9606117413, 9617749383, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 227941 := by decide +kernel

def plan : Schedule 3170149919 3173796963 9606117413 9617749383 :=
  .leaf slice bounds.1

end Direct300.S0826
