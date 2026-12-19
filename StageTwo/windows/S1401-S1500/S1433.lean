import Direct300.Schedule

namespace Direct300.S1433

def slice : Slice := ⟨5353909672, 5357467801, 16669839486, 16681484497, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 222384 := by decide +kernel

def plan : Schedule 5353909672 5357467801 16669839486 16681484497 :=
  .leaf slice bounds.1

end Direct300.S1433
