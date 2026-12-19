import Direct300.Schedule

namespace Direct300.S7107

def slice : Slice := ⟨24650122668, 24653434588, 82740722761, 82752366711, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206995 := by decide +kernel

def plan : Schedule 24650122668 24653434588 82740722761 82752366711 :=
  .leaf slice bounds.1

end Direct300.S7107
