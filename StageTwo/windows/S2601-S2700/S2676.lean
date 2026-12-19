import Direct300.Schedule

namespace Direct300.S2676

def slice : Slice := ⟨9707529776, 9710987860, 31144586204, 31156231215, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216131 := by decide +kernel

def plan : Schedule 9707529776 9710987860 31144586204 31156231215 :=
  .leaf slice bounds.1

end Direct300.S2676
