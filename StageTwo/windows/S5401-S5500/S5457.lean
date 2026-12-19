import Direct300.Schedule

namespace Direct300.S5457

def slice : Slice := ⟨19155389733, 19158739897, 63528206242, 63539850190, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209386 := by decide +kernel

def plan : Schedule 19155389733 19158739897 63528206242 63539850190 :=
  .leaf slice bounds.1

end Direct300.S5457
