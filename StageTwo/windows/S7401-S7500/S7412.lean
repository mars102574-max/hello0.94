import Direct300.Schedule

namespace Direct300.S7412

def slice : Slice := ⟨25659338496, 25662644411, 86292127330, 86303771280, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206620 := by decide +kernel

def plan : Schedule 25659338496 25662644411 86292127330 86303771280 :=
  .leaf slice bounds.1

end Direct300.S7412
