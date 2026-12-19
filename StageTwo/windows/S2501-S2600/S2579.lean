import Direct300.Schedule

namespace Direct300.S2579

def slice : Slice := ⟨9371815272, 9375279116, 30015020291, 30026665299, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216491 := by decide +kernel

def plan : Schedule 9371815272 9375279116 30015020291 30026665299 :=
  .leaf slice bounds.1

end Direct300.S2579
