import Direct300.Schedule

namespace Direct300.S1017

def slice : Slice := ⟨3863223464, 3866834895, 11827823612, 11839455582, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 225715 := by decide +kernel

def plan : Schedule 3863223464 3866834895 11827823612 11839455582 :=
  .leaf slice bounds.1

end Direct300.S1017
