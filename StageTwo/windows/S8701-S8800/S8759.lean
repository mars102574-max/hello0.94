import Direct300.Schedule

namespace Direct300.S8759

def slice : Slice := ⟨30096007491, 30099289753, 101976527179, 101988171127, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205142 := by decide +kernel

def plan : Schedule 30096007491 30099289753 101976527179 101988171127 :=
  .leaf slice bounds.1

end Direct300.S8759
