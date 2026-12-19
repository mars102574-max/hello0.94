import Direct300.Schedule

namespace Direct300.S7196

def slice : Slice := ⟨24944804989, 24948115128, 83777034259, 83788678208, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206884 := by decide +kernel

def plan : Schedule 24944804989 24948115128 83777034259 83788678208 :=
  .leaf slice bounds.1

end Direct300.S7196
