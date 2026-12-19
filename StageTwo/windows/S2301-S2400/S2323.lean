import Direct300.Schedule

namespace Direct300.S2323

def slice : Slice := ⟨8483001842, 8486482099, 27033897878, 27045542885, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 217517 := by decide +kernel

def plan : Schedule 8483001842 8486482099 27033897878 27045542885 :=
  .leaf slice bounds.1

end Direct300.S2323
