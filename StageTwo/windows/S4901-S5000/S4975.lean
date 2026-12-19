import Direct300.Schedule

namespace Direct300.S4975

def slice : Slice := ⟨17537382855, 17540746611, 57915822629, 57927466578, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210235 := by decide +kernel

def plan : Schedule 17537382855 17540746611 57915822629 57927466578 :=
  .leaf slice bounds.1

end Direct300.S4975
