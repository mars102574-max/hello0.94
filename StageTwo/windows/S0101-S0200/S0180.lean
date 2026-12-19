import Direct300.Schedule

namespace Direct300.S0180

def slice : Slice := ⟨744990921, 748927201, 2085747718, 2097396233, 11648515⟩

theorem bounds : slice.Valid ∧ slice.pages = 246018 := by decide +kernel

def plan : Schedule 744990921 748927201 2085747718 2097396233 :=
  .leaf slice bounds.1

end Direct300.S0180
