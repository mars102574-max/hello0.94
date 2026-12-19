import Direct300.Schedule

namespace Direct300.S4098

def slice : Slice := ⟨14575060212, 14578453135, 47703789612, 47715434623, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212058 := by decide +kernel

def plan : Schedule 14575060212 14578453135 47703789612 47715434623 :=
  .leaf slice bounds.1

end Direct300.S4098
