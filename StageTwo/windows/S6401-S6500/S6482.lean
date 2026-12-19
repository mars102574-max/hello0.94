import Direct300.Schedule

namespace Direct300.S6482

def slice : Slice := ⟨22576101101, 22579426249, 75463254384, 75474898331, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207822 := by decide +kernel

def plan : Schedule 22576101101 22579426249 75463254384 75474898331 :=
  .leaf slice bounds.1

end Direct300.S6482
