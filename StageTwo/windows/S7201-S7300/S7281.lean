import Direct300.Schedule

namespace Direct300.S7281

def slice : Slice := ⟨25226096159, 25229404620, 84766769958, 84778413908, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206779 := by decide +kernel

def plan : Schedule 25226096159 25229404620 84766769958 84778413908 :=
  .leaf slice bounds.1

end Direct300.S7281
