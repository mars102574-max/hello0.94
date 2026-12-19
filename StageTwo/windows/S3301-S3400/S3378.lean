import Direct300.Schedule

namespace Direct300.S3378

def slice : Slice := ⟨12121982661, 12125404825, 39319382825, 39331027834, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213886 := by decide +kernel

def plan : Schedule 12121982661 12125404825 39319382825 39331027834 :=
  .leaf slice bounds.1

end Direct300.S3378
