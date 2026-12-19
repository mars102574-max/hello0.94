import Direct300.Schedule

namespace Direct300.S0463

def slice : Slice := ⟨1829522988, 1833272812, 5383712441, 5395344413, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 234364 := by decide +kernel

def plan : Schedule 1829522988 1833272812 5383712441 5395344413 :=
  .leaf slice bounds.1

end Direct300.S0463
