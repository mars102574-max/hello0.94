import Direct300.Schedule

namespace Direct300.S0212

def slice : Slice := ⟨870502016, 874409629, 2458711702, 2470371969, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 244226 := by decide +kernel

def plan : Schedule 870502016 874409629 2458711702 2470371969 :=
  .leaf slice bounds.1

end Direct300.S0212
