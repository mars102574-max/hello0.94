import Direct300.Schedule

namespace Direct300.S8909

def slice : Slice := ⟨30588168505, 30591448381, 103723119590, 103734763540, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204993 := by decide +kernel

def plan : Schedule 30588168505 30591448381 103723119590 103734763540 :=
  .leaf slice bounds.1

end Direct300.S8909
