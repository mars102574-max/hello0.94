import Direct300.Schedule

namespace Direct300.S2307

def slice : Slice := ⟨8427308457, 8430789806, 26847577726, 26859222737, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 217585 := by decide +kernel

def plan : Schedule 8427308457 8430789806 26847577726 26859222737 :=
  .leaf slice bounds.1

end Direct300.S2307
