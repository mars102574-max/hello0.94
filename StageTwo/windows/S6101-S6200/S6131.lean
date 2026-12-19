import Direct300.Schedule

namespace Direct300.S6131

def slice : Slice := ⟨21407571317, 21410904516, 71376228140, 71387872089, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208325 := by decide +kernel

def plan : Schedule 21407571317 21410904516 71376228140 71387872089 :=
  .leaf slice bounds.1

end Direct300.S6131
