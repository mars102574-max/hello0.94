import Direct300.Schedule

namespace Direct300.S2330

def slice : Slice := ⟨8507362222, 8510842006, 27115412943, 27127057954, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 217487 := by decide +kernel

def plan : Schedule 8507362222 8510842006 27115412943 27127057954 :=
  .leaf slice bounds.1

end Direct300.S2330
