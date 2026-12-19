import Direct300.Schedule

namespace Direct300.S1989

def slice : Slice := ⟨7316582033, 7320086945, 23144464729, 23156109737, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 219057 := by decide +kernel

def plan : Schedule 7316582033 7320086945 23144464729 23156109737 :=
  .leaf slice bounds.1

end Direct300.S1989
