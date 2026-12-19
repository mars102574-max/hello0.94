import Direct300.Schedule

namespace Direct300.S5009

def slice : Slice := ⟨17651733969, 17655096720, 58311716908, 58323360856, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210172 := by decide +kernel

def plan : Schedule 17651733969 17655096720 58311716908 58323360856 :=
  .leaf slice bounds.1

end Direct300.S5009
