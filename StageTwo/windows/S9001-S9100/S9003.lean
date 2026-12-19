import Direct300.Schedule

namespace Direct300.S9003

def slice : Slice := ⟨30896408177, 30899686579, 104817650835, 104829294784, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204901 := by decide +kernel

def plan : Schedule 30896408177 30899686579 104817650835 104829294784 :=
  .leaf slice bounds.1

end Direct300.S9003
