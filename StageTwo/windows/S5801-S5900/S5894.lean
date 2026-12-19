import Direct300.Schedule

namespace Direct300.S5894

def slice : Slice := ⟨20616926786, 20620265709, 68616612132, 68628256080, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208683 := by decide +kernel

def plan : Schedule 20616926786 20620265709 68616612132 68628256080 :=
  .leaf slice bounds.1

end Direct300.S5894
