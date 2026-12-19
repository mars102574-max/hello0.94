import Direct300.Schedule

namespace Direct300.S5006

def slice : Slice := ⟨17641645538, 17645008377, 58276785061, 58288429007, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 210178 := by decide +kernel

def plan : Schedule 17641645538 17645008377 58276785061 58288429007 :=
  .leaf slice bounds.1

end Direct300.S5006
