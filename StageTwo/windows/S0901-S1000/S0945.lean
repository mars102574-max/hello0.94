import Direct300.Schedule

namespace Direct300.S0945

def slice : Slice := ⟨3602750425, 3606374350, 10990321796, 11001953767, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 226496 := by decide +kernel

def plan : Schedule 3602750425 3606374350 10990321796 11001953767 :=
  .leaf slice bounds.1

end Direct300.S0945
