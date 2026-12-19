import Direct300.Schedule

namespace Direct300.S7003

def slice : Slice := ⟨24305572462, 24308886493, 81529752022, 81541395970, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207127 := by decide +kernel

def plan : Schedule 24305572462 24308886493 81529752022 81541395970 :=
  .leaf slice bounds.1

end Direct300.S7003
