import Direct300.Schedule

namespace Direct300.S8409

def slice : Slice := ⟨28946214660, 28949502668, 97901144889, 97912788837, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205501 := by decide +kernel

def plan : Schedule 28946214660 28949502668 97901144889 97912788837 :=
  .leaf slice bounds.1

end Direct300.S8409
