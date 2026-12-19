import Direct300.Schedule

namespace Direct300.S8017

def slice : Slice := ⟨27656000247, 27659295007, 93336716720, 93348360671, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205923 := by decide +kernel

def plan : Schedule 27656000247 27659295007 93336716720 93348360671 :=
  .leaf slice bounds.1

end Direct300.S8017
