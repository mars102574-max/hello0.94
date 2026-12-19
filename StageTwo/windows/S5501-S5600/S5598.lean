import Direct300.Schedule

namespace Direct300.S5598

def slice : Slice := ⟨19627500551, 19630846985, 65170003107, 65181647057, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209153 := by decide +kernel

def plan : Schedule 19627500551 19630846985 65170003107 65181647057 :=
  .leaf slice bounds.1

end Direct300.S5598
