import Direct300.Schedule

namespace Direct300.S3135

def slice : Slice := ⟨11289021001, 11292454596, 36489645533, 36501290542, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214600 := by decide +kernel

def plan : Schedule 11289021001 11292454596 36489645533 36501290542 :=
  .leaf slice bounds.1

end Direct300.S3135
