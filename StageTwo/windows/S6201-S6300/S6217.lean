import Direct300.Schedule

namespace Direct300.S6217

def slice : Slice := ⟨21694140459, 21697471641, 72377607788, 72389251741, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 208199 := by decide +kernel

def plan : Schedule 21694140459 21697471641 72377607788 72389251741 :=
  .leaf slice bounds.1

end Direct300.S6217
