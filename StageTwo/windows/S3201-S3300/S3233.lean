import Direct300.Schedule

namespace Direct300.S3233

def slice : Slice := ⟨11625282997, 11628711869, 37630856459, 37642501465, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 214305 := by decide +kernel

def plan : Schedule 11625282997 11628711869 37630856459 37642501465 :=
  .leaf slice bounds.1

end Direct300.S3233
