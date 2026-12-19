import Direct300.Schedule

namespace Direct300.S7661

def slice : Slice := ⟨26481924197, 26485225405, 89191470731, 89203114680, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206326 := by decide +kernel

def plan : Schedule 26481924197 26485225405 89191470731 89203114680 :=
  .leaf slice bounds.1

end Direct300.S7661
