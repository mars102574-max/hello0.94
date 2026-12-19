import Direct300.Schedule

namespace Direct300.S8979

def slice : Slice := ⟨30817721843, 30821000620, 104538196050, 104549839999, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204924 := by decide +kernel

def plan : Schedule 30817721843 30821000620 104538196050 104549839999 :=
  .leaf slice bounds.1

end Direct300.S8979
