import Direct300.Schedule

namespace Direct300.S2578

def slice : Slice := ⟨9368351367, 9371815272, 30003375281, 30015020291, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216495 := by decide +kernel

def plan : Schedule 9368351367 9371815272 30003375281 30015020291 :=
  .leaf slice bounds.1

end Direct300.S2578
