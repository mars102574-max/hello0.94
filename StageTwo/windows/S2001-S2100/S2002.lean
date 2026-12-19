import Direct300.Schedule

namespace Direct300.S2002

def slice : Slice := ⟨7362139637, 7365643508, 23295849850, 23307494859, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218992 := by decide +kernel

def plan : Schedule 7362139637 7365643508 23295849850 23307494859 :=
  .leaf slice bounds.1

end Direct300.S2002
