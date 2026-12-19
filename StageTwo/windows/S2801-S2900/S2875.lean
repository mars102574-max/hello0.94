import Direct300.Schedule

namespace Direct300.S2875

def slice : Slice := ⟨10394571308, 10398018254, 33461943082, 33473588093, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215435 := by decide +kernel

def plan : Schedule 10394571308 10398018254 33461943082 33473588093 :=
  .leaf slice bounds.1

end Direct300.S2875
