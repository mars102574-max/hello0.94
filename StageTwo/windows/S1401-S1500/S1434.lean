import Direct300.Schedule

namespace Direct300.S1434

def slice : Slice := ⟨5357467801, 5361025815, 16681484497, 16693129505, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 222376 := by decide +kernel

def plan : Schedule 5357467801 5361025815 16681484497 16693129505 :=
  .leaf slice bounds.1

end Direct300.S1434
