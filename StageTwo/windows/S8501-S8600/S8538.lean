import Direct300.Schedule

namespace Direct300.S8538

def slice : Slice := ⟨29370229903, 29373515763, 99403214362, 99414858308, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 205367 := by decide +kernel

def plan : Schedule 29370229903 29373515763 99403214362 99414858308 :=
  .leaf slice bounds.1

end Direct300.S8538
