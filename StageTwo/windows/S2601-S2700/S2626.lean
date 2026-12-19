import Direct300.Schedule

namespace Direct300.S2626

def slice : Slice := ⟨9534550869, 9538011893, 30562335735, 30573980744, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216314 := by decide +kernel

def plan : Schedule 9534550869 9538011893 30562335735 30573980744 :=
  .leaf slice bounds.1

end Direct300.S2626
