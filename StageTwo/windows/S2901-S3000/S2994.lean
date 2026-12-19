import Direct300.Schedule

namespace Direct300.S2994

def slice : Slice := ⟨10804385330, 10807826009, 34847699203, 34859344214, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215043 := by decide +kernel

def plan : Schedule 10804385330 10807826009 34847699203 34859344214 :=
  .leaf slice bounds.1

end Direct300.S2994
