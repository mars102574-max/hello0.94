import Direct300.Schedule

namespace Direct300.S8684

def slice : Slice := ⟨29849791895, 29853075367, 101103230975, 101114874922, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205217 := by decide +kernel

def plan : Schedule 29849791895 29853075367 101103230975 101114874922 :=
  .leaf slice bounds.1

end Direct300.S8684
