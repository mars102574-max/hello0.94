import Direct300.Schedule

namespace Direct300.S0733

def slice : Slice := ⟨2830020132, 2833687936, 8524344238, 8535976209, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 229238 := by decide +kernel

def plan : Schedule 2830020132 2833687936 8524344238 8535976209 :=
  .leaf slice bounds.1

end Direct300.S0733
