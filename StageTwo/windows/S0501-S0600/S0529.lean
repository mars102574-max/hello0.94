import Direct300.Schedule

namespace Direct300.S0529

def slice : Slice := ⟨2076206995, 2079932664, 6151422437, 6163054406, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 232855 := by decide +kernel

def plan : Schedule 2076206995 2079932664 6151422437 6163054406 :=
  .leaf slice bounds.1

end Direct300.S0529
