import Direct300.Schedule

namespace Direct300.S0368

def slice : Slice := ⟨1471027853, 1474829284, 4277713241, 4289373507, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 237590 := by decide +kernel

def plan : Schedule 1471027853 1474829284 4277713241 4289373507 :=
  .leaf slice bounds.1

end Direct300.S0368
