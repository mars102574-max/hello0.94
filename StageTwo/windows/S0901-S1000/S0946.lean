import Direct300.Schedule

namespace Direct300.S0946

def slice : Slice := ⟨3606374350, 3609998094, 11001953767, 11013585737, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 226484 := by decide +kernel

def plan : Schedule 3606374350 3609998094 11001953767 11013585737 :=
  .leaf slice bounds.1

end Direct300.S0946
