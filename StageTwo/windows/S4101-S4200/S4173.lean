import Direct300.Schedule

namespace Direct300.S4173

def slice : Slice := ⟨14829428434, 14832818637, 48577165319, 48588810330, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 211888 := by decide +kernel

def plan : Schedule 14829428434 14832818637 48577165319 48588810330 :=
  .leaf slice bounds.1

end Direct300.S4173
