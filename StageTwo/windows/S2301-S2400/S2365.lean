import Direct300.Schedule

namespace Direct300.S2365

def slice : Slice := ⟨8629114585, 8632592019, 27522988273, 27534633284, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 217340 := by decide +kernel

def plan : Schedule 8629114585 8632592019 27522988273 27534633284 :=
  .leaf slice bounds.1

end Direct300.S2365
