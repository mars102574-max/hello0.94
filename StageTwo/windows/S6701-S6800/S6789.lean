import Direct300.Schedule

namespace Direct300.S6789

def slice : Slice := ⟨23595893641, 23599212127, 79037946849, 79049590801, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207406 := by decide +kernel

def plan : Schedule 23595893641 23599212127 79037946849 79049590801 :=
  .leaf slice bounds.1

end Direct300.S6789
