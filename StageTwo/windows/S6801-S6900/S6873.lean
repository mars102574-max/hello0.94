import Direct300.Schedule

namespace Direct300.S6873

def slice : Slice := ⟨23874572943, 23877889662, 80016038601, 80027682550, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207295 := by decide +kernel

def plan : Schedule 23874572943 23877889662 80016038601 80027682550 :=
  .leaf slice bounds.1

end Direct300.S6873
