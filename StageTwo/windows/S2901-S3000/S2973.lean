import Direct300.Schedule

namespace Direct300.S2973

def slice : Slice := ⟨10732119147, 10735560912, 34603154005, 34614799016, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215111 := by decide +kernel

def plan : Schedule 10732119147 10735560912 34603154005 34614799016 :=
  .leaf slice bounds.1

end Direct300.S2973
