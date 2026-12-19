import Direct300.Schedule

namespace Direct300.S2000

def slice : Slice := ⟨7355131656, 7358635687, 23272559832, 23284204843, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 219002 := by decide +kernel

def plan : Schedule 7355131656 7358635687 23272559832 23284204843 :=
  .leaf slice bounds.1

end Direct300.S2000
