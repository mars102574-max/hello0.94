import Direct300.Schedule

namespace Direct300.S4915

def slice : Slice := ⟨17335502957, 17338868505, 57217185662, 57228829613, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210347 := by decide +kernel

def plan : Schedule 17335502957 17338868505 57217185662 57228829613 :=
  .leaf slice bounds.1

end Direct300.S4915
