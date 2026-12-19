import Direct300.Schedule

namespace Direct300.S0603

def slice : Slice := ⟨2351030301, 2354732530, 7012188189, 7023820157, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 231390 := by decide +kernel

def plan : Schedule 2351030301 2354732530 7012188189 7023820157 :=
  .leaf slice bounds.1

end Direct300.S0603
