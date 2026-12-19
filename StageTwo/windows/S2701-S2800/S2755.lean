import Direct300.Schedule

namespace Direct300.S2755

def slice : Slice := ⟨9980540909, 9983994466, 32064541952, 32076186961, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215848 := by decide +kernel

def plan : Schedule 9980540909 9983994466 32064541952 32076186961 :=
  .leaf slice bounds.1

end Direct300.S2755
