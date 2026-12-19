import Direct300.Schedule

namespace Direct300.S2549

def slice : Slice := ⟨9267871647, 9271337321, 29665670009, 29677315019, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216605 := by decide +kernel

def plan : Schedule 9267871647 9271337321 29665670009 29677315019 :=
  .leaf slice bounds.1

end Direct300.S2549
