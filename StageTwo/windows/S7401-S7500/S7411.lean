import Direct300.Schedule

namespace Direct300.S7411

def slice : Slice := ⟨25656032562, 25659338496, 86280483382, 86292127330, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206621 := by decide +kernel

def plan : Schedule 25656032562 25659338496 86280483382 86292127330 :=
  .leaf slice bounds.1

end Direct300.S7411
