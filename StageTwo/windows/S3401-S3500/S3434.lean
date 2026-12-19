import Direct300.Schedule

namespace Direct300.S3434

def slice : Slice := ⟨12313554684, 12316974340, 39971503354, 39983148361, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213729 := by decide +kernel

def plan : Schedule 12313554684 12316974340 39971503354 39983148361 :=
  .leaf slice bounds.1

end Direct300.S3434
