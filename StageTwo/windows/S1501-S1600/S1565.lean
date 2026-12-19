import Direct300.Schedule

namespace Direct300.S1565

def slice : Slice := ⟨5822620423, 5826164094, 18206980732, 18218625740, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 221480 := by decide +kernel

def plan : Schedule 5822620423 5826164094 18206980732 18218625740 :=
  .leaf slice bounds.1

end Direct300.S1565
