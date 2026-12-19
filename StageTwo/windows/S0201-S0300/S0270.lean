import Direct300.Schedule

namespace Direct300.S0270

def slice : Slice := ⟨1095735337, 1099595669, 3135007147, 3146667411, 11660264⟩

theorem bounds : slice.Valid ∧ slice.pages = 241271 := by decide +kernel

def plan : Schedule 1095735337 1099595669 3135007147 3146667411 :=
  .leaf slice bounds.1

end Direct300.S0270
