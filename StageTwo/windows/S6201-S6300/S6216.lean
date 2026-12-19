import Direct300.Schedule

namespace Direct300.S6216

def slice : Slice := ⟨21690809255, 21694140459, 72365963841, 72377607788, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208201 := by decide +kernel

def plan : Schedule 21690809255 21694140459 72365963841 72377607788 :=
  .leaf slice bounds.1

end Direct300.S6216
