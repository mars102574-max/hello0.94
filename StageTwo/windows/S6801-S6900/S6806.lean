import Direct300.Schedule

namespace Direct300.S6806

def slice : Slice := ⟨23652305015, 23655623141, 79235893989, 79247537938, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207383 := by decide +kernel

def plan : Schedule 23652305015 23655623141 79235893989 79247537938 :=
  .leaf slice bounds.1

end Direct300.S6806
