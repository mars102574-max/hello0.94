import Direct300.Schedule

namespace Direct300.S1393

def slice : Slice := ⟨5211489274, 5215052072, 16204039109, 16215684117, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 222675 := by decide +kernel

def plan : Schedule 5211489274 5215052072 16204039109 16215684117 :=
  .leaf slice bounds.1

end Direct300.S1393
