import Direct300.Schedule

namespace Direct300.S6267

def slice : Slice := ⟨21860671071, 21864001092, 72959805262, 72971449209, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208127 := by decide +kernel

def plan : Schedule 21860671071 21864001092 72959805262 72971449209 :=
  .leaf slice bounds.1

end Direct300.S6267
