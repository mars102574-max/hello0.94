import Direct300.Schedule

namespace Direct300.S1540

def slice : Slice := ⟨5733994501, 5737540806, 17915855495, 17927500506, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 221645 := by decide +kernel

def plan : Schedule 5733994501 5737540806 17915855495 17927500506 :=
  .leaf slice bounds.1

end Direct300.S1540
