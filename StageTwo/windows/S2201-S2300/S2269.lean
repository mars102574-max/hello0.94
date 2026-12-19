import Direct300.Schedule

namespace Direct300.S2269

def slice : Slice := ⟨8294966214, 8298450186, 26405067367, 26416712378, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 217749 := by decide +kernel

def plan : Schedule 8294966214 8298450186 26405067367 26416712378 :=
  .leaf slice bounds.1

end Direct300.S2269
