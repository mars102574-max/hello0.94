import Direct300.Schedule

namespace Direct300.S5812

def slice : Slice := ⟨20343050675, 20346391637, 67661808282, 67673452230, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208811 := by decide +kernel

def plan : Schedule 20343050675 20346391637 67661808282 67673452230 :=
  .leaf slice bounds.1

end Direct300.S5812
