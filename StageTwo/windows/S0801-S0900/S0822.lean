import Direct300.Schedule

namespace Direct300.S0822

def slice : Slice := ⟨3155559647, 3159207530, 9559589535, 9571221505, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 227993 := by decide +kernel

def plan : Schedule 3155559647 3159207530 9559589535 9571221505 :=
  .leaf slice bounds.1

end Direct300.S0822
