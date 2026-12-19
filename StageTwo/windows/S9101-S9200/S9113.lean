import Direct300.Schedule

namespace Direct300.S9113

def slice : Slice := ⟨31256939381, 31260216080, 106098485268, 106110129219, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204794 := by decide +kernel

def plan : Schedule 31256939381 31260216080 106098485268 106110129219 :=
  .leaf slice bounds.1

end Direct300.S9113
