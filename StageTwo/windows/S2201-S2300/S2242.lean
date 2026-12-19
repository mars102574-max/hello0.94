import Direct300.Schedule

namespace Direct300.S2242

def slice : Slice := ⟨8200872530, 8204358394, 26090652114, 26102297121, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 217867 := by decide +kernel

def plan : Schedule 8200872530 8204358394 26090652114 26102297121 :=
  .leaf slice bounds.1

end Direct300.S2242
