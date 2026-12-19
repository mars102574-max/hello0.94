import Direct300.Schedule

namespace Direct300.S6967

def slice : Slice := ⟨24186253682, 24189568452, 81110569843, 81122213793, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207174 := by decide +kernel

def plan : Schedule 24186253682 24189568452 81110569843 81122213793 :=
  .leaf slice bounds.1

end Direct300.S6967
