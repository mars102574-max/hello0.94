import Direct300.Schedule

namespace Direct300.S4154

def slice : Slice := ⟨14765007747, 14768398634, 48355910140, 48367555151, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 211931 := by decide +kernel

def plan : Schedule 14765007747 14768398634 48355910140 48367555151 :=
  .leaf slice bounds.1

end Direct300.S4154
