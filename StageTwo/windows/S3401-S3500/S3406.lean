import Direct300.Schedule

namespace Direct300.S3406

def slice : Slice := ⟨12217786228, 12221207132, 39645443090, 39657088096, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 213807 := by decide +kernel

def plan : Schedule 12217786228 12221207132 39645443090 39657088096 :=
  .leaf slice bounds.1

end Direct300.S3406
