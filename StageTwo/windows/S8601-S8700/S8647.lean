import Direct300.Schedule

namespace Direct300.S8647

def slice : Slice := ⟨29728292000, 29731576073, 100672404848, 100684048794, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 205255 := by decide +kernel

def plan : Schedule 29728292000 29731576073 100672404848 100684048794 :=
  .leaf slice bounds.1

end Direct300.S8647
