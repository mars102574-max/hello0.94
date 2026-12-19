import Direct300.Schedule

namespace Direct300.S2863

def slice : Slice := ⟨10353203757, 10356651350, 33322202967, 33333847976, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215475 := by decide +kernel

def plan : Schedule 10353203757 10356651350 33322202967 33333847976 :=
  .leaf slice bounds.1

end Direct300.S2863
