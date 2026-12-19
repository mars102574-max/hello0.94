import Direct300.Schedule

namespace Direct300.S4155

def slice : Slice := ⟨14768398634, 14771789485, 48367555151, 48379200161, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211929 := by decide +kernel

def plan : Schedule 14768398634 14771789485 48367555151 48379200161 :=
  .leaf slice bounds.1

end Direct300.S4155
