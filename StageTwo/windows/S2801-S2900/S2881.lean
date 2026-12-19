import Direct300.Schedule

namespace Direct300.S2881

def slice : Slice := ⟨10415252173, 10418698796, 33531813137, 33543458148, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215414 := by decide +kernel

def plan : Schedule 10415252173 10418698796 33531813137 33543458148 :=
  .leaf slice bounds.1

end Direct300.S2881
