import Direct300.Schedule

namespace Direct300.S8054

def slice : Slice := ⟨27777894593, 27781188700, 93767542848, 93779186798, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205882 := by decide +kernel

def plan : Schedule 27777894593 27781188700 93767542848 93779186798 :=
  .leaf slice bounds.1

end Direct300.S8054
