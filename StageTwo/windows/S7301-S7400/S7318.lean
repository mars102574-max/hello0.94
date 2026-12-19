import Direct300.Schedule

namespace Direct300.S7318

def slice : Slice := ⟨25348496157, 25351803893, 85197596087, 85209240034, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206734 := by decide +kernel

def plan : Schedule 25348496157 25351803893 85197596087 85209240034 :=
  .leaf slice bounds.1

end Direct300.S7318
