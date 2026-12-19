import Direct300.Schedule

namespace Direct300.S4289

def slice : Slice := ⟨15222454822, 15225840921, 49927986413, 49939631422, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211632 := by decide +kernel

def plan : Schedule 15222454822 15225840921 49927986413 49939631422 :=
  .leaf slice bounds.1

end Direct300.S4289
