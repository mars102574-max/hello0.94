import Direct300.Schedule

namespace Direct300.S2205

def slice : Slice := ⟨8071845610, 8075334110, 25659786763, 25671431773, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218032 := by decide +kernel

def plan : Schedule 8071845610 8075334110 25659786763 25671431773 :=
  .leaf slice bounds.1

end Direct300.S2205
