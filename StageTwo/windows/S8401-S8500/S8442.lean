import Direct300.Schedule

namespace Direct300.S8442

def slice : Slice := ⟨29054710080, 29057997535, 98285395219, 98297039167, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205466 := by decide +kernel

def plan : Schedule 29054710080 29057997535 98285395219 98297039167 :=
  .leaf slice bounds.1

end Direct300.S8442
