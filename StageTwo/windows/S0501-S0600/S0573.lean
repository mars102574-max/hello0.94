import Direct300.Schedule

namespace Direct300.S0573

def slice : Slice := ⟨2239823601, 2243534933, 6663229099, 6674861069, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 231959 := by decide +kernel

def plan : Schedule 2239823601 2243534933 6663229099 6674861069 :=
  .leaf slice bounds.1

end Direct300.S0573
