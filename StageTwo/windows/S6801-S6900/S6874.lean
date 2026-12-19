import Direct300.Schedule

namespace Direct300.S6874

def slice : Slice := ⟨23877889662, 23881206360, 80027682550, 80039326499, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207294 := by decide +kernel

def plan : Schedule 23877889662 23881206360 80027682550 80039326499 :=
  .leaf slice bounds.1

end Direct300.S6874
