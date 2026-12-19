import Direct300.Schedule

namespace Direct300.S0825

def slice : Slice := ⟨3166502666, 3170149919, 9594485445, 9606117413, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 227954 := by decide +kernel

def plan : Schedule 3166502666 3170149919 9594485445 9606117413 :=
  .leaf slice bounds.1

end Direct300.S0825
