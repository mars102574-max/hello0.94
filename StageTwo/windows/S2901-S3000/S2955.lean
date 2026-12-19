import Direct300.Schedule

namespace Direct300.S2955

def slice : Slice := ⟨10670158487, 10673601189, 34393543838, 34405188847, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215169 := by decide +kernel

def plan : Schedule 10670158487 10673601189 34393543838 34405188847 :=
  .leaf slice bounds.1

end Direct300.S2955
