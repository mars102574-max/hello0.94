import Direct300.Schedule

namespace Direct300.S2296

def slice : Slice := ⟨8389009101, 8392491204, 26719482621, 26731127631, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217632 := by decide +kernel

def plan : Schedule 8389009101 8392491204 26719482621 26731127631 :=
  .leaf slice bounds.1

end Direct300.S2296
