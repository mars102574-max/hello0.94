import Direct300.Schedule

namespace Direct300.S0666

def slice : Slice := ⟨2583715095, 2587399723, 7745002274, 7756634242, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 230290 := by decide +kernel

def plan : Schedule 2583715095 2587399723 7745002274 7756634242 :=
  .leaf slice bounds.1

end Direct300.S0666
