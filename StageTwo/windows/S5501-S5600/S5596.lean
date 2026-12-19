import Direct300.Schedule

namespace Direct300.S5596

def slice : Slice := ⟨19620807605, 19624154091, 65146715208, 65158359158, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209156 := by decide +kernel

def plan : Schedule 19620807605 19624154091 65146715208 65158359158 :=
  .leaf slice bounds.1

end Direct300.S5596
