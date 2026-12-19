import Direct300.Schedule

namespace Direct300.S0823

def slice : Slice := ⟨3159207530, 3162855203, 9571221505, 9582853474, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 227980 := by decide +kernel

def plan : Schedule 3159207530 3162855203 9571221505 9582853474 :=
  .leaf slice bounds.1

end Direct300.S0823
