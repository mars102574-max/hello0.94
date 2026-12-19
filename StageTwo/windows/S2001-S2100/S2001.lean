import Direct300.Schedule

namespace Direct300.S2001

def slice : Slice := ⟨7358635687, 7362139637, 23284204843, 23295849850, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 218997 := by decide +kernel

def plan : Schedule 7358635687 7362139637 23284204843 23295849850 :=
  .leaf slice bounds.1

end Direct300.S2001
