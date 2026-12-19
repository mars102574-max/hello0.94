import Direct300.Schedule

namespace Direct300.S6132

def slice : Slice := ⟨21410904516, 21414237692, 71387872089, 71399516041, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208324 := by decide +kernel

def plan : Schedule 21410904516 21414237692 71387872089 71399516041 :=
  .leaf slice bounds.1

end Direct300.S6132
