import Direct300.Schedule

namespace Direct300.S8995

def slice : Slice := ⟨30870180398, 30873458925, 104724499240, 104736143190, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204908 := by decide +kernel

def plan : Schedule 30870180398 30873458925 104724499240 104736143190 :=
  .leaf slice bounds.1

end Direct300.S8995
