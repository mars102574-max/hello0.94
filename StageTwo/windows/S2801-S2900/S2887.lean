import Direct300.Schedule

namespace Direct300.S2887

def slice : Slice := ⟨10435931104, 10439377405, 33601683193, 33613328204, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215394 := by decide +kernel

def plan : Schedule 10435931104 10439377405 33601683193 33613328204 :=
  .leaf slice bounds.1

end Direct300.S2887
