import Direct300.Schedule

namespace Direct300.S6785

def slice : Slice := ⟨23582619488, 23585938058, 78991371051, 79003015000, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207411 := by decide +kernel

def plan : Schedule 23582619488 23585938058 78991371051 79003015000 :=
  .leaf slice bounds.1

end Direct300.S6785
