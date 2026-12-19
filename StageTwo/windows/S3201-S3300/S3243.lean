import Direct300.Schedule

namespace Direct300.S3243

def slice : Slice := ⟨11659569595, 11662997994, 37747306552, 37758951559, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 214275 := by decide +kernel

def plan : Schedule 11659569595 11662997994 37747306552 37758951559 :=
  .leaf slice bounds.1

end Direct300.S3243
