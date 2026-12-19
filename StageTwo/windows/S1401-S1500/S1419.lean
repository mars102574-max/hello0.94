import Direct300.Schedule

namespace Direct300.S1419

def slice : Slice := ⟨5304083754, 5307643501, 16506809353, 16518454363, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 222485 := by decide +kernel

def plan : Schedule 5304083754 5307643501 16506809353 16518454363 :=
  .leaf slice bounds.1

end Direct300.S1419
