import Direct300.Schedule

namespace Direct300.S1990

def slice : Slice := ⟨7320086945, 7323591777, 23156109737, 23167754746, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219052 := by decide +kernel

def plan : Schedule 7320086945 7323591777 23156109737 23167754746 :=
  .leaf slice bounds.1

end Direct300.S1990
