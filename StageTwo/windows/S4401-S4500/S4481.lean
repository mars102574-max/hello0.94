import Direct300.Schedule

namespace Direct300.S4481

def slice : Slice := ⟨15871923061, 15875302319, 52163711619, 52175355570, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211204 := by decide +kernel

def plan : Schedule 15871923061 15875302319 52163711619 52175355570 :=
  .leaf slice bounds.1

end Direct300.S4481
