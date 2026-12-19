import Direct300.Schedule

namespace Direct300.S5077

def slice : Slice := ⟨17880334328, 17883695092, 59103505468, 59115149417, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210048 := by decide +kernel

def plan : Schedule 17880334328 17883695092 59103505468 59115149417 :=
  .leaf slice bounds.1

end Direct300.S5077
