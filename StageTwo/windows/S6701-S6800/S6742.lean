import Direct300.Schedule

namespace Direct300.S6742

def slice : Slice := ⟨23439900894, 23443220378, 78490681227, 78502325178, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207468 := by decide +kernel

def plan : Schedule 23439900894 23443220378 78490681227 78502325178 :=
  .leaf slice bounds.1

end Direct300.S6742
