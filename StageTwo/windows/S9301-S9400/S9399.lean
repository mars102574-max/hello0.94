import Direct300.Schedule

namespace Direct300.S9399

def slice : Slice := ⟨32193455271, 32196727643, 109428654799, 109440298748, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204524 := by decide +kernel

def plan : Schedule 32193455271 32196727643 109428654799 109440298748 :=
  .leaf slice bounds.1

end Direct300.S9399
