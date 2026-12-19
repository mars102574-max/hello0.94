import Direct300.Schedule

namespace Direct300.S0560

def slice : Slice := ⟨2191547649, 2195263088, 6512013493, 6523645463, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 232215 := by decide +kernel

def plan : Schedule 2191547649 2195263088 6512013493 6523645463 :=
  .leaf slice bounds.1

end Direct300.S0560
