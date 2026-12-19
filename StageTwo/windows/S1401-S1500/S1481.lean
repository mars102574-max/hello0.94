import Direct300.Schedule

namespace Direct300.S1481

def slice : Slice := ⟨5524571720, 5528124429, 17228799938, 17240444947, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 222045 := by decide +kernel

def plan : Schedule 5524571720 5528124429 17228799938 17240444947 :=
  .leaf slice bounds.1

end Direct300.S1481
