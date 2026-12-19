import Direct300.Schedule

namespace Direct300.S2008

def slice : Slice := ⟨7383161666, 7386665059, 23365719907, 23377364917, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218963 := by decide +kernel

def plan : Schedule 7383161666 7386665059 23365719907 23377364917 :=
  .leaf slice bounds.1

end Direct300.S2008
