import Direct300.Schedule

namespace Direct300.S2408

def slice : Slice := ⟨8778584495, 8782059093, 28023723679, 28035368686, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 217163 := by decide +kernel

def plan : Schedule 8778584495 8782059093 28023723679 28035368686 :=
  .leaf slice bounds.1

end Direct300.S2408
