import Direct300.Schedule

namespace Direct300.S7171

def slice : Slice := ⟨24862045047, 24865355683, 83485935524, 83497579470, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206915 := by decide +kernel

def plan : Schedule 24862045047 24865355683 83485935524 83497579470 :=
  .leaf slice bounds.1

end Direct300.S7171
