import Direct300.Schedule

namespace Direct300.S5731

def slice : Slice := ⟨20072349109, 20075692116, 66718648378, 66730292326, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208938 := by decide +kernel

def plan : Schedule 20072349109 20075692116 66718648378 66730292326 :=
  .leaf slice bounds.1

end Direct300.S5731
