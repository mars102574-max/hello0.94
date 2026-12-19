import Direct300.Schedule

namespace Direct300.S0732

def slice : Slice := ⟨2826352091, 2830020132, 8512712270, 8524344238, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 229253 := by decide +kernel

def plan : Schedule 2826352091 2830020132 8512712270 8524344238 :=
  .leaf slice bounds.1

end Direct300.S0732
