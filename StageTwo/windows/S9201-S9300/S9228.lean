import Direct300.Schedule

namespace Direct300.S9228

def slice : Slice := ⟨31633659363, 31636934305, 107437539450, 107449183401, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204684 := by decide +kernel

def plan : Schedule 31633659363 31636934305 107437539450 107449183401 :=
  .leaf slice bounds.1

end Direct300.S9228
