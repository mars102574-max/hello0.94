import Direct300.Schedule

namespace Direct300.S0824

def slice : Slice := ⟨3162855203, 3166502666, 9582853474, 9594485445, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 227967 := by decide +kernel

def plan : Schedule 3162855203 3166502666 9582853474 9594485445 :=
  .leaf slice bounds.1

end Direct300.S0824
