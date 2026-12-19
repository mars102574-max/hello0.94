import Direct300.Schedule

namespace Direct300.S9400

def slice : Slice := ⟨32196727643, 32200000000, 109440298748, 109451942696, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204523 := by decide +kernel

def plan : Schedule 32196727643 32200000000 109440298748 109451942696 :=
  .leaf slice bounds.1

end Direct300.S9400
