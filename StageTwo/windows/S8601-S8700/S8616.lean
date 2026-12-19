import Direct300.Schedule

namespace Direct300.S8616

def slice : Slice := ⟨29626477630, 29629762209, 100311442414, 100323086363, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205287 := by decide +kernel

def plan : Schedule 29626477630 29629762209 100311442414 100323086363 :=
  .leaf slice bounds.1

end Direct300.S8616
