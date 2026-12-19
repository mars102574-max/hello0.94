import Direct300.Schedule

namespace Direct300.S1874

def slice : Slice := ⟨6912969109, 6916483572, 21805288643, 21816933653, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219654 := by decide +kernel

def plan : Schedule 6912969109 6916483572 21805288643 21816933653 :=
  .leaf slice bounds.1

end Direct300.S1874
