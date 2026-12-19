import Direct300.Schedule

namespace Direct300.S2688

def slice : Slice := ⟨9749022943, 9752480330, 31284326320, 31295971329, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216087 := by decide +kernel

def plan : Schedule 9749022943 9752480330 31284326320 31295971329 :=
  .leaf slice bounds.1

end Direct300.S2688
