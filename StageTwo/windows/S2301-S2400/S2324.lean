import Direct300.Schedule

namespace Direct300.S2324

def slice : Slice := ⟨8486482099, 8489962289, 27045542885, 27057187895, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217512 := by decide +kernel

def plan : Schedule 8486482099 8489962289 27045542885 27057187895 :=
  .leaf slice bounds.1

end Direct300.S2324
