import Direct300.Schedule

namespace Direct300.S0736

def slice : Slice := ⟨2841022828, 2844689917, 8559240149, 8570872116, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 229194 := by decide +kernel

def plan : Schedule 2841022828 2844689917 8559240149 8570872116 :=
  .leaf slice bounds.1

end Direct300.S0736
