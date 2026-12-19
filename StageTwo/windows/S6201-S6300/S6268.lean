import Direct300.Schedule

namespace Direct300.S6268

def slice : Slice := ⟨21864001092, 21867331091, 72971449209, 72983093159, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208125 := by decide +kernel

def plan : Schedule 21864001092 21867331091 72971449209 72983093159 :=
  .leaf slice bounds.1

end Direct300.S6268
