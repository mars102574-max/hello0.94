import Direct300.Schedule

namespace Direct300.S0356

def slice : Slice := ⟨1425370473, 1429178124, 4137790047, 4149450311, 11660264⟩

theorem bounds : slice.Valid ∧ slice.pages = 237979 := by decide +kernel

def plan : Schedule 1425370473 1429178124 4137790047 4149450311 :=
  .leaf slice bounds.1

end Direct300.S0356
