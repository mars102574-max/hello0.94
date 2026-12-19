import Direct300.Schedule

namespace Direct300.S5129

def slice : Slice := ⟨18055055726, 18058414989, 59708990837, 59720634785, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209954 := by decide +kernel

def plan : Schedule 18055055726 18058414989 59708990837 59720634785 :=
  .leaf slice bounds.1

end Direct300.S5129
