import Direct300.Schedule

namespace Direct300.S0606

def slice : Slice := ⟨2362136105, 2365837452, 7047084097, 7058716067, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 231335 := by decide +kernel

def plan : Schedule 2362136105 2365837452 7047084097 7058716067 :=
  .leaf slice bounds.1

end Direct300.S0606
