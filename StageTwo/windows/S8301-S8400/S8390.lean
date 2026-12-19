import Direct300.Schedule

namespace Direct300.S8390

def slice : Slice := ⟨28883739313, 28887027640, 97679909850, 97691553798, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205521 := by decide +kernel

def plan : Schedule 28883739313 28887027640 97679909850 97691553798 :=
  .leaf slice bounds.1

end Direct300.S8390
