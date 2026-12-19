import Direct300.Schedule

namespace Direct300.S6712

def slice : Slice := ⟨23340306442, 23343626567, 78141362745, 78153006693, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207508 := by decide +kernel

def plan : Schedule 23340306442 23343626567 78141362745 78153006693 :=
  .leaf slice bounds.1

end Direct300.S6712
