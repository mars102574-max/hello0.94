import Direct300.Schedule

namespace Direct300.S6618

def slice : Slice := ⟨23028118481, 23031440636, 77046831501, 77058475449, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207635 := by decide +kernel

def plan : Schedule 23028118481 23031440636 77046831501 77058475449 :=
  .leaf slice bounds.1

end Direct300.S6618
