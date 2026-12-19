import Direct300.Schedule

namespace Direct300.S2310

def slice : Slice := ⟨8437752297, 8441233440, 26882512754, 26894157762, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217572 := by decide +kernel

def plan : Schedule 8437752297 8441233440 26882512754 26894157762 :=
  .leaf slice bounds.1

end Direct300.S2310
