import Direct300.Schedule

namespace Direct300.S8886

def slice : Slice := ⟨30512727007, 30516007246, 103455308755, 103466952705, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205015 := by decide +kernel

def plan : Schedule 30512727007 30516007246 103455308755 103466952705 :=
  .leaf slice bounds.1

end Direct300.S8886
