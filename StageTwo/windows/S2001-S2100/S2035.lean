import Direct300.Schedule

namespace Direct300.S2035

def slice : Slice := ⟨7477725468, 7481226727, 23680135163, 23691780170, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 218829 := by decide +kernel

def plan : Schedule 7477725468 7481226727 23680135163 23691780170 :=
  .leaf slice bounds.1

end Direct300.S2035
