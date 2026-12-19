import Direct300.Schedule

namespace Direct300.S0397

def slice : Slice := ⟨1581068299, 1584855572, 4615860964, 4627521229, 11660265⟩

theorem bounds : slice.Valid ∧ slice.pages = 236705 := by decide +kernel

def plan : Schedule 1581068299 1584855572 4615860964 4627521229 :=
  .leaf slice bounds.1

end Direct300.S0397
