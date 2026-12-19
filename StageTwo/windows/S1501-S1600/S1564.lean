import Direct300.Schedule

namespace Direct300.S1564

def slice : Slice := ⟨5819076647, 5822620423, 18195335720, 18206980732, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 221486 := by decide +kernel

def plan : Schedule 5819076647 5822620423 18195335720 18206980732 :=
  .leaf slice bounds.1

end Direct300.S1564
