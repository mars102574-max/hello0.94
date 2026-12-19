import Direct300.Schedule

namespace Direct300.S2962

def slice : Slice := ⟨10694256305, 10697698642, 34475058902, 34486703911, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215147 := by decide +kernel

def plan : Schedule 10694256305 10697698642 34475058902 34486703911 :=
  .leaf slice bounds.1

end Direct300.S2962
