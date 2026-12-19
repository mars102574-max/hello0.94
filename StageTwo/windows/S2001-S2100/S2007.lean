import Direct300.Schedule

namespace Direct300.S2007

def slice : Slice := ⟨7379658194, 7383161666, 23354074898, 23365719907, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218967 := by decide +kernel

def plan : Schedule 7379658194 7383161666 23354074898 23365719907 :=
  .leaf slice bounds.1

end Direct300.S2007
