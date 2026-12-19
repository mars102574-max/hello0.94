import Direct300.Schedule

namespace Direct300.S6358

def slice : Slice := ⟨22163609002, 22166936940, 74019404655, 74031048607, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207997 := by decide +kernel

def plan : Schedule 22163609002 22166936940 74019404655 74031048607 :=
  .leaf slice bounds.1

end Direct300.S6358
