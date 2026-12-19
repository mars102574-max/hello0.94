import Direct300.Schedule

namespace Direct300.S1016

def slice : Slice := ⟨3859611866, 3863223464, 11816191641, 11827823612, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 225725 := by decide +kernel

def plan : Schedule 3859611866 3863223464 11816191641 11827823612 :=
  .leaf slice bounds.1

end Direct300.S1016
