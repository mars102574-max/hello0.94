import Direct300.Schedule

namespace Direct300.S2985

def slice : Slice := ⟨10773416901, 10776858044, 34742894117, 34754539127, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215072 := by decide +kernel

def plan : Schedule 10773416901 10776858044 34742894117 34754539127 :=
  .leaf slice bounds.1

end Direct300.S2985
