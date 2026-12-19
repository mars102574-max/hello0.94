import Direct300.Schedule

namespace Direct300.S2018

def slice : Slice := ⟨7418192018, 7421694617, 23482170003, 23493815012, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218913 := by decide +kernel

def plan : Schedule 7418192018 7421694617 23482170003 23493815012 :=
  .leaf slice bounds.1

end Direct300.S2018
