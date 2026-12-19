import Direct300.Schedule

namespace Direct300.S4990

def slice : Slice := ⟨17587836088, 17591199400, 58090481870, 58102125819, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210207 := by decide +kernel

def plan : Schedule 17587836088 17591199400 58090481870 58102125819 :=
  .leaf slice bounds.1

end Direct300.S4990
