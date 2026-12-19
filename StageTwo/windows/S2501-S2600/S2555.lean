import Direct300.Schedule

namespace Direct300.S2555

def slice : Slice := ⟨9288664769, 9292130075, 29735540064, 29747185074, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216582 := by decide +kernel

def plan : Schedule 9288664769 9292130075 29735540064 29747185074 :=
  .leaf slice bounds.1

end Direct300.S2555
