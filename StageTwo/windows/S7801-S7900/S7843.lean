import Direct300.Schedule

namespace Direct300.S7843

def slice : Slice := ⟨27082440855, 27085738727, 91310669523, 91322313473, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206117 := by decide +kernel

def plan : Schedule 27082440855 27085738727 91310669523 91322313473 :=
  .leaf slice bounds.1

end Direct300.S7843
