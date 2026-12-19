import Direct300.Schedule

namespace Direct300.S8068

def slice : Slice := ⟨27824010492, 27827304353, 93930558140, 93942202088, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205867 := by decide +kernel

def plan : Schedule 27824010492 27827304353 93930558140 93942202088 :=
  .leaf slice bounds.1

end Direct300.S8068
