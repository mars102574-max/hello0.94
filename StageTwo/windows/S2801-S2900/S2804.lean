import Direct300.Schedule

namespace Direct300.S2804

def slice : Slice := ⟨10149699313, 10153150133, 32635147412, 32646792420, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215677 := by decide +kernel

def plan : Schedule 10149699313 10153150133 32635147412 32646792420 :=
  .leaf slice bounds.1

end Direct300.S2804
