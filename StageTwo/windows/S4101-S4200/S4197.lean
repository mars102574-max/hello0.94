import Direct300.Schedule

namespace Direct300.S4197

def slice : Slice := ⟨14910783411, 14914172755, 48856645547, 48868290557, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211834 := by decide +kernel

def plan : Schedule 14910783411 14914172755 48856645547 48868290557 :=
  .leaf slice bounds.1

end Direct300.S4197
