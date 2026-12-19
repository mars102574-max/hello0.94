import Direct300.Schedule

namespace Direct300.S2050

def slice : Slice := ⟨7530236147, 7533736235, 23854810304, 23866455313, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218756 := by decide +kernel

def plan : Schedule 7530236147 7533736235 23854810304 23866455313 :=
  .leaf slice bounds.1

end Direct300.S2050
