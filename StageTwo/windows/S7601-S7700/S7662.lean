import Direct300.Schedule

namespace Direct300.S7662

def slice : Slice := ⟨26485225405, 26488526595, 89203114680, 89214758630, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206325 := by decide +kernel

def plan : Schedule 26485225405 26488526595 89203114680 89214758630 :=
  .leaf slice bounds.1

end Direct300.S7662
