import Direct300.Schedule

namespace Direct300.S8274

def slice : Slice := ⟨28502178572, 28505468866, 96329211718, 96340855669, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205644 := by decide +kernel

def plan : Schedule 28502178572 28505468866 96329211718 96340855669 :=
  .leaf slice bounds.1

end Direct300.S8274
