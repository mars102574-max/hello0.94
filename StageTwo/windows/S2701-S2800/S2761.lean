import Direct300.Schedule

namespace Direct300.S2761

def slice : Slice := ⟨10001261407, 10004714626, 32134412007, 32146057016, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215827 := by decide +kernel

def plan : Schedule 10001261407 10004714626 32134412007 32146057016 :=
  .leaf slice bounds.1

end Direct300.S2761
