import Direct300.Schedule

namespace Direct300.S0605

def slice : Slice := ⟨2358434465, 2362136105, 7035452129, 7047084097, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 231353 := by decide +kernel

def plan : Schedule 2358434465 2362136105 7035452129 7047084097 :=
  .leaf slice bounds.1

end Direct300.S0605
