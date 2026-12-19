import Direct300.Schedule

namespace Direct300.S8078

def slice : Slice := ⟨27856948313, 27860241999, 94046997634, 94058641585, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205856 := by decide +kernel

def plan : Schedule 27856948313 27860241999 94046997634 94058641585 :=
  .leaf slice bounds.1

end Direct300.S8078
