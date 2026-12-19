import Direct300.Schedule

namespace Direct300.S3341

def slice : Slice := ⟨11995330699, 11998754545, 38888517475, 38900162484, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213991 := by decide +kernel

def plan : Schedule 11995330699 11998754545 38888517475 38900162484 :=
  .leaf slice bounds.1

end Direct300.S3341
