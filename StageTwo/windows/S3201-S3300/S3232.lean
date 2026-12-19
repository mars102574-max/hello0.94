import Direct300.Schedule

namespace Direct300.S3232

def slice : Slice := ⟨11621854076, 11625282997, 37619211447, 37630856459, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214308 := by decide +kernel

def plan : Schedule 11621854076 11625282997 37619211447 37630856459 :=
  .leaf slice bounds.1

end Direct300.S3232
