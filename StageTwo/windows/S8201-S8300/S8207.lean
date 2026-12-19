import Direct300.Schedule

namespace Direct300.S8207

def slice : Slice := ⟨28281689848, 28284981292, 95549067107, 95560711058, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205716 := by decide +kernel

def plan : Schedule 28281689848 28284981292 95549067107 95560711058 :=
  .leaf slice bounds.1

end Direct300.S8207
