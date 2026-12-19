import Direct300.Schedule

namespace Direct300.S4172

def slice : Slice := ⟨14826038195, 14829428434, 48565520308, 48577165319, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 211890 := by decide +kernel

def plan : Schedule 14826038195 14829428434 48565520308 48577165319 :=
  .leaf slice bounds.1

end Direct300.S4172
