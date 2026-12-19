import Direct300.Schedule

namespace Direct300.S2030

def slice : Slice := ⟨7460217992, 7463719644, 23621910115, 23633555122, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 218854 := by decide +kernel

def plan : Schedule 7460217992 7463719644 23621910115 23633555122 :=
  .leaf slice bounds.1

end Direct300.S2030
