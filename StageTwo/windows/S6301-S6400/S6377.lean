import Direct300.Schedule

namespace Direct300.S6377

def slice : Slice := ⟨22226835928, 22230163434, 74240639694, 74252283643, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207970 := by decide +kernel

def plan : Schedule 22226835928 22230163434 74240639694 74252283643 :=
  .leaf slice bounds.1

end Direct300.S6377
