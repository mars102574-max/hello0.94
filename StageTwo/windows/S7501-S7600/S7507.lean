import Direct300.Schedule

namespace Direct300.S7507

def slice : Slice := ⟨25973314886, 25976618985, 87398302526, 87409946474, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206507 := by decide +kernel

def plan : Schedule 25973314886 25976618985 87398302526 87409946474 :=
  .leaf slice bounds.1

end Direct300.S7507
