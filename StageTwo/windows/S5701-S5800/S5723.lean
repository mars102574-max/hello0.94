import Direct300.Schedule

namespace Direct300.S5723

def slice : Slice := ⟨20045604137, 20048947347, 66625496785, 66637140732, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208951 := by decide +kernel

def plan : Schedule 20045604137 20048947347 66625496785 66637140732 :=
  .leaf slice bounds.1

end Direct300.S5723
