import Direct300.Schedule

namespace Direct300.S5128

def slice : Slice := ⟨18051696433, 18055055726, 59697346886, 59708990837, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209956 := by decide +kernel

def plan : Schedule 18051696433 18055055726 59697346886 59708990837 :=
  .leaf slice bounds.1

end Direct300.S5128
