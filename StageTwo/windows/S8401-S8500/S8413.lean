import Direct300.Schedule

namespace Direct300.S8413

def slice : Slice := ⟨28959366592, 28962654533, 97947720686, 97959364635, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205497 := by decide +kernel

def plan : Schedule 28959366592 28962654533 97947720686 97959364635 :=
  .leaf slice bounds.1

end Direct300.S8413
