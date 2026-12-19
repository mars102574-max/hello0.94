import Direct300.Schedule

namespace Direct300.S0581

def slice : Slice := ⟨2269505559, 2273214413, 6756284857, 6767916825, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 231804 := by decide +kernel

def plan : Schedule 2269505559 2273214413 6756284857 6767916825 :=
  .leaf slice bounds.1

end Direct300.S0581
