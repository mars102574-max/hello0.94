import Direct300.Schedule

namespace Direct300.S0398

def slice : Slice := ⟨1584855572, 1588642377, 4627521229, 4639181494, 11660265⟩

theorem bounds : slice.Valid ∧ slice.pages = 236676 := by decide +kernel

def plan : Schedule 1584855572 1588642377 4627521229 4639181494 :=
  .leaf slice bounds.1

end Direct300.S0398
