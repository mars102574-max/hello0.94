import Direct300.Schedule

namespace Direct300.S4021

def slice : Slice := ⟨14313694446, 14317090217, 46807123887, 46818768894, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 212236 := by decide +kernel

def plan : Schedule 14313694446 14317090217 46807123887 46818768894 :=
  .leaf slice bounds.1

end Direct300.S4021
