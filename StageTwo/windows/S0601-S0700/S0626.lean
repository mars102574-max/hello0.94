import Direct300.Schedule

namespace Direct300.S0626

def slice : Slice := ⟨2436107916, 2439803496, 7279723490, 7291355460, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 230974 := by decide +kernel

def plan : Schedule 2436107916 2439803496 7279723490 7291355460 :=
  .leaf slice bounds.1

end Direct300.S0626
