import Direct300.Schedule

namespace Direct300.S0198

def slice : Slice := ⟨815694870, 819616050, 2295467975, 2307128242, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 245074 := by decide +kernel

def plan : Schedule 815694870 819616050 2295467975 2307128242 :=
  .leaf slice bounds.1

end Direct300.S0198
