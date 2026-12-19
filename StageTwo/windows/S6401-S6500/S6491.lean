import Direct300.Schedule

namespace Direct300.S6491

def slice : Slice := ⟨22606026635, 22609351583, 75568049927, 75579693876, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207810 := by decide +kernel

def plan : Schedule 22606026635 22609351583 75568049927 75579693876 :=
  .leaf slice bounds.1

end Direct300.S6491
