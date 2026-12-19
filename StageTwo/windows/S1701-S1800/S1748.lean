import Direct300.Schedule

namespace Direct300.S1748

def slice : Slice := ⟨6469442848, 6472968537, 20338017457, 20349662466, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220356 := by decide +kernel

def plan : Schedule 6469442848 6472968537 20338017457 20349662466 :=
  .leaf slice bounds.1

end Direct300.S1748
