import Direct300.Schedule

namespace Direct300.S7896

def slice : Slice := ⟨27257203173, 27260500089, 91927798841, 91939442791, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206058 := by decide +kernel

def plan : Schedule 27257203173 27260500089 91927798841 91939442791 :=
  .leaf slice bounds.1

end Direct300.S7896
