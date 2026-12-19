import Direct300.Schedule

namespace Direct300.S5057

def slice : Slice := ⟨17813112945, 17816474290, 58870626481, 58882270428, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210085 := by decide +kernel

def plan : Schedule 17813112945 17816474290 58870626481 58882270428 :=
  .leaf slice bounds.1

end Direct300.S5057
